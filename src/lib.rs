use::std::{fmt, ops};

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct Fraction {
    // The sign is represented by the numerator
    pub numerator: isize,
    // The denominator is always positive
    pub denominator: usize,
}

/// greatest common divisor
#[inline]
const fn gcd(mut a: usize, mut b: usize) -> usize {
    if a == 0 || b == 0 {
        return a | b
    }

    // one division brings operands of very different sizes together
    if a.leading_zeros().abs_diff(b.leading_zeros()) > 8 {
        (a, b) = if a > b { (b, a % b) } else { (a, b % a) };
        if b == 0 {
            return a
        }
    }

    // binary GCD: shifts and subtractions are cheaper than hardware division
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        let diff = a.abs_diff(b);
        if diff == 0 {
            return a << shift
        }
        if b < a {
            a = b;
        }
        b = diff;
    }
}

/// number of decimal digits
#[inline]
const fn digits(n: usize) -> usize {
    match n.checked_ilog10() {
        Some(log) => log as usize + 1,
        None => 1,
    }
}

/// 分数の構造体
impl Fraction {
    /// creates a new fraction
    #[inline]
    pub const fn new(numerator: isize, denominator: usize) -> Self {
        Self {
            numerator,
            denominator,
        }
    }

    /// length of the fraction string
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// assert_eq!(Fraction::new( 1, 2).len(), 3); //  "1/2" is 3 characters long
    /// assert_eq!(Fraction::new(-1, 3).len(), 4); // "-1/3" is 4 characters long
    /// assert_eq!(Fraction::new( 1, 1).len(), 1); //    "1" is 1 character  long
    /// ```
    #[inline]
    pub fn len(&self) -> usize {
        let numerator_len = self.numerator.is_negative() as usize
            + digits(self.numerator.unsigned_abs());

        if self.denominator == 1 {
            return numerator_len
        }

        let denominator_len = digits(self.denominator);

        numerator_len + 1 + denominator_len
    }

    /// reduces the fraction
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let mut fraction = Fraction::new(4, 8);
    /// fraction.reduce();
    /// assert_eq!(fraction, Fraction::new(1, 2));
    /// ```
    #[inline]
    pub const fn reduce(&mut self) {
        // integers are always reduced
        if self.denominator == 1 {
            return
        }

        let numerator = self.numerator.unsigned_abs();
        let gcd = gcd(numerator, self.denominator);

        // return if the fraction is already reduced
        if gcd == 1 {
            return
        }

        self.numerator    = self.numerator.signum() * (numerator / gcd) as isize;
        self.denominator /= gcd;
    }

    #[inline]
    pub const fn abs(self) -> Self {
        Self {
            numerator: self.numerator.abs(),
            denominator: self.denominator,
        }
    }

    #[inline]
    pub const fn as_f64(&self) -> f64 {
        self.numerator as f64 / self.denominator as f64
    }
}

/// Match two fractions into their common denominator
///
/// # Examples
/// ```
/// use zeuhl_fraction::{Fraction, match_each_denominator};
/// let mut a = Fraction::new(1, 2);
/// let mut b = Fraction::new(3, 4);
/// match_each_denominator(&mut a, &mut b);
/// assert_eq!(a, Fraction::new(2, 4));
/// assert_eq!(b, Fraction::new(3, 4));
/// ```
#[inline]
pub const fn match_each_denominator(a: &mut Fraction, b: &mut Fraction) {

    // return if the denominators are the same
    if a.denominator == b.denominator {
        return
    }

    assert!(a.denominator != 0 && b.denominator != 0, "denominator must not be zero");

    let gcd = gcd(a.denominator, b.denominator);
    let a_scale = b.denominator / gcd;
    let b_scale = a.denominator / gcd;
    a.numerator *= a_scale as isize;
    b.numerator *= b_scale as isize;
    a.denominator *= a_scale;
    b.denominator = a.denominator;
}

impl ops::Add for Fraction {
    type Output = Self;

    /// adds two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// let result = a + b;
    /// assert_eq!(result, Fraction::new(5, 4));
    /// ```
    #[inline]
    fn add(mut self, mut other: Self) -> Self {
        match_each_denominator(&mut self, &mut other);

        let numerator   = self.numerator + other.numerator;
        let denominator = self.denominator;

        let mut result = Self { numerator, denominator };
        result.reduce();
        result
    }
}

impl ops::AddAssign for Fraction {
    /// adds two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let mut a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// a += b;
    /// assert_eq!(a, Fraction::new(5, 4));
    /// ```
    #[inline]
    fn add_assign(&mut self, mut other: Self) {
        match_each_denominator(self, &mut other);

        self.numerator += other.numerator;
        self.reduce();
    }
}

impl ops::Sub for Fraction {
    type Output = Self;

    /// subtracts two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// let result = a - b;
    /// assert_eq!(result, Fraction::new(-1, 4));
    /// ```
    #[inline]
    fn sub(mut self, mut other: Self) -> Self {
        match_each_denominator(&mut self, &mut other);

        let numerator   = self.numerator - other.numerator;
        let denominator = self.denominator;

        let mut result = Self { numerator, denominator };
        result.reduce();
        result
    }
}

impl ops::SubAssign for Fraction {
    /// subtracts two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let mut a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// a -= b;
    /// assert_eq!(a, Fraction::new(-1, 4));
    /// ```
    #[inline]
    fn sub_assign(&mut self, mut other: Self) {
        match_each_denominator(self, &mut other);

        self.numerator -= other.numerator;
        self.reduce();
    }
}

impl ops::Mul for Fraction {
    type Output = Self;

    /// multiplies two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// let result = a * b;
    /// assert_eq!(result, Fraction::new(3, 8));
    /// ```
    #[inline]
    fn mul(self, other: Self) -> Self {
        let numerator   = self.numerator   * other.numerator;
        let denominator = self.denominator * other.denominator;

        let mut result = Self { numerator, denominator };
        result.reduce();
        result
    }
}

impl ops::MulAssign for Fraction {
    /// multiplies two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let mut a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// a *= b;
    /// assert_eq!(a, Fraction::new(3, 8));
    /// ```
    #[inline]
    fn mul_assign(&mut self, other: Self) {
        self.numerator   *= other.numerator;
        self.denominator *= other.denominator;
        self.reduce();
    }
}

impl ops::Div for Fraction {
    type Output = Self;

    /// divides two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// let result = a / b;
    /// assert_eq!(result, Fraction::new(2, 3));
    /// ```
    #[inline]
    fn div(self, other: Self) -> Self {
        // if the signs are different, the result is negative
        let sign_is_different = self.numerator.is_negative() ^ other.numerator.is_negative();

        let mut numerator   = self.numerator.abs() * (other.denominator     as isize);
        let     denominator = self.denominator     * other.numerator.unsigned_abs();

        if sign_is_different {
            numerator *= -1;
        }

        let mut result = Self {
            numerator,
            denominator,
        };
        result.reduce();
        result
    }
}

impl ops::DivAssign for Fraction {
    /// divides two fractions
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let mut a = Fraction::new(1, 2);
    /// let b = Fraction::new(3, 4);
    /// a /= b;
    /// assert_eq!(a, Fraction::new(2, 3));
    /// ```
    #[inline]
    fn div_assign(&mut self, other: Self) {
        let sign_is_different = self.numerator.is_negative() ^ other.numerator.is_negative();

        self.numerator   = self.numerator.abs() * (other.denominator     as isize);
        self.denominator *= other.numerator.unsigned_abs();

        if sign_is_different {
            self.numerator *= -1;
        }

        self.reduce();
    }
}

impl fmt::Display for Fraction {
    /// formats the fraction as a string
    ///
    /// # Examples
    /// ```
    /// use zeuhl_fraction::Fraction;
    ///
    /// let fraction = Fraction::new(1, 2);
    /// assert_eq!(fraction.to_string(), "1/2");
    /// ```
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {

        // if the denominator is 1, just print the numerator
        if self.denominator == 1 {
            return write!(f, "{}", self.numerator);
        }
        write!(f, "{}/{}", self.numerator, self.denominator)
    }
}

// TESTS ARE HERE BELOW

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_positive() {
        let mut a = Fraction::new(1, 2);
        let     b = Fraction::new(3, 4);
        a += b;
        assert_eq!(a, Fraction::new(5, 4));
    }

    #[test]
    fn add_negative() {
        let mut a = Fraction::new(-1, 2);
        let     b = Fraction::new(-3, 4);
        a += b;
        assert_eq!(a, Fraction::new(-5, 4));
    }

    #[test]
    fn sub_positive() {
        let mut a = Fraction::new(1, 2);
        let     b = Fraction::new(3, 4);
        a -= b;
        assert_eq!(a, Fraction::new(-1, 4));
    }

    #[test]
    fn dsub_negative() {
        let mut a = Fraction::new(-1, 2);
        let     b = Fraction::new(-3, 4);
        a -= b;
        assert_eq!(a, Fraction::new(1, 4));
    }

    #[test]
    fn mul_p_p() {
        let a = Fraction::new(1, 2);
        let b = Fraction::new(3, 4);
        let result = a * b;
        assert_eq!(result, Fraction::new(3, 8));
    }

    #[test]
    fn mul_p_n() {
        let a = Fraction::new( 1, 2);
        let b = Fraction::new(-3, 4);
        let result = a * b;
        assert_eq!(result, Fraction::new(-3, 8));
    }

    #[test]
    fn mul_n_p() {
        let a = Fraction::new(-1, 2);
        let b = Fraction::new( 3, 4);
        let result = a * b;
        assert_eq!(result, Fraction::new(-3, 8));
    }

    #[test]
    fn mul_n_n() {
        let a = Fraction::new(-1, 2);
        let b = Fraction::new(-3, 4);
        let result = a * b;
        assert_eq!(result, Fraction::new(3, 8));
    }

    #[test]
    fn div_p_p() {
        let a = Fraction::new(1, 2);
        let b = Fraction::new(3, 4);
        let result = a / b;
        assert_eq!(result, Fraction::new(2, 3));
    }

    #[test]
    fn div_p_n() {
        let a = Fraction::new( 1, 2);
        let b = Fraction::new(-3, 4);
        let result = a / b;
        assert_eq!(result, Fraction::new(-2, 3));
    }

    #[test]
    fn div_n_p() {
        let a = Fraction::new(-1, 2);
        let b = Fraction::new( 3, 4);
        let result = a / b;
        assert_eq!(result, Fraction::new(-2, 3));
    }

    #[test]
    fn div_n_n() {
        let a = Fraction::new(-1, 2);
        let b = Fraction::new(-3, 4);
        let result = a / b;
        assert_eq!(result, Fraction::new(2, 3));
    }

    #[test]
    fn div_n_n_assign() {
        let mut a = Fraction::new(-1, 2);
        let b = Fraction::new(-3, 4);
        a /= b;
        assert_eq!(a, Fraction::new(2, 3));
    }

    #[test]
    fn med() {
        let mut a = Fraction::new(1, 2);
        let mut b = Fraction::new(3, 4);
        match_each_denominator(&mut a, &mut b);
        assert_eq!(a, Fraction::new(2, 4));
        assert_eq!(b, Fraction::new(3, 4));
    }

    #[test]
    #[inline]
    fn reduce() {
        let mut a = Fraction::new(4, 8);
        a.reduce();
        assert_eq!(a, Fraction::new(1, 2));
    }

    #[test]
    fn gcd_test() {
        assert_eq!(gcd(12, 8), 4);
        assert_eq!(gcd(7, 5), 1);
    }

    #[test]
    fn gcd_matches_euclid() {
        fn euclid(a: usize, b: usize) -> usize {
            if b == 0 { a } else { euclid(b, a % b) }
        }

        let large = [1 << 20, 3 << 20, 999_983, usize::MAX - 1, usize::MAX, 1 << (usize::BITS - 1)];
        for a in (0..200).chain(large) {
            for b in (0..200).chain(large) {
                assert_eq!(gcd(a, b), euclid(a, b), "gcd({a}, {b})");
            }
        }
    }

    #[test]
    fn reduce_min() {
        let mut a = Fraction::new(isize::MIN, 1 << (isize::BITS - 1));
        a.reduce();
        assert_eq!(a, Fraction::new(-1, 1));
    }

    #[test]
    #[should_panic(expected = "denominator must not be zero")]
    fn add_zero_denominator() {
        let _ = Fraction::new(1, 0) + Fraction::new(1, 2);
    }

    #[test]
    fn len_matches_display() {
        for numerator in [isize::MIN, -100, -99, -1, 0, 1, 9, 10, 99, 100, isize::MAX] {
            for denominator in [0, 1, 9, 10, 99, 100, usize::MAX] {
                let a = Fraction::new(numerator, denominator);
                assert_eq!(a.len(), a.to_string().len());
            }
        }
    }

    #[test]
    fn format_positive() {
        let a = Fraction::new(1, 2);
        assert_eq!(a.to_string(), "1/2");
    }

    #[test]
    fn format_negative() {
        let a = Fraction::new(-1, 2);
        assert_eq!(a.to_string(), "-1/2");
    }

    #[test]
    fn format_integer() {
        let a = Fraction::new(5, 1);
        assert_eq!(a.to_string(), "5");
    }
}
