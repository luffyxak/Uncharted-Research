import Pack

/-! The cell checker: truncated two-variable Taylor polynomials in (momentum, step), all coordinates packed into one `Nat`. -/

namespace Tuning

/-- Shape and constants. `n` rows, monomials `ε₁^i ε₂^j` with `i ≤ D1`, `j ≤ D2`. -/
structure Cst where
  (n D1 D2 s r w : ℕ)
  (ones I1 J1 R0 R1 Jm msk K1 K2 E0 : ℕ)

namespace Cst
variable (c : Cst)
abbrev J : ℕ := c.D2 + 1
abbrev H : ℕ := 2 ^ (c.r + 3)
end Cst

/-- cell: `p,p1,q,q1,g,h` in units `2^-s`, `HF` bias of the forcing, `U` bound of the impulse response -/
structure Cell where
  (p p1 q q1 g h HF U : ℕ)

def cst0 (c : Cst) (a : Cell) : ℕ :=
  (2 ^ c.s * c.H + a.q * c.H + a.g * c.H) * c.ones + a.q1 * c.H * c.I1 + a.h * c.H * c.J1 + a.g * a.HF * c.R0 + a.h * a.HF * c.R1
def cst1 (c : Cst) (a : Cell) : ℕ := a.p * c.H * c.ones + a.p1 * c.H * c.I1

/-- one step of heavy ball on the packed polynomials -/
def stepP (c : Cst) (a : Cell) (mI sI sJ sh C0 C1 Y Yp F : ℕ) : ℕ :=
  Nat.land ((a.p * Y + a.p1 * (Y % mI * sI) + C0
    - (a.q * Yp + a.q1 * (Yp % mI * sI) + a.g * (Y + F) + a.h * (Nat.land (Y + F) c.Jm * sJ) + C1)) / sh) c.msk

/-- absolute values of biased lanes -/
def absP (c : Cst) (K3 H2 : ℕ) (D : ℕ) : ℕ :=
  let sg := Nat.land (D / 2 ^ (c.r + 3)) c.ones
  2 * Nat.land D (sg * (H2 - 1)) + K3 - (D + H2 * sg)

/-- check of the block inequalities at one time: active row `k`, table `C`. -/
def conP (c : Cst) (K3 rw top R2 k C Y : ℕ) : Bool :=
  let D := Y + K3 - Nat.land (Y / 2 ^ (c.w * k)) c.E0 * c.R0
  Nat.beq (Nat.land (C - (D % rw + (absP c K3 (2 * c.H) D / rw) % (rw - 1) + R2)) top) top

def rngP (c : Cst) (K3 Y : ℕ) : Bool := Nat.beq (Nat.land (Y + c.K1) c.K2) K3

/-- main loop over the prescribed sequence of (row, forcing, table) -/
def loopP (c : Cst) (a : Cell) (K3 mI sI sJ sh rw top R2 C0 C1 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (k, F, C) :: l, Y, Yp =>
    rngP c K3 Y && conP c K3 rw top R2 k C Y && loopP c a K3 mI sI sJ sh rw top R2 C0 C1 l (stepP c a mI sI sJ sh C0 C1 Y Yp F) Y

/-- bound (in units `2^-s`) of what one step neglects -/
def ulps (c : Cst) (a : Cell) (B1 B2 : ℕ) : ℕ := ((a.p1 + a.q1) * B1 + a.h * B2) / 2 ^ c.s + 1 + (c.D1 + 1) * (c.D2 + 1)

def cellP (c : Cst) (B1 B2 : ℕ) (Y0 : ℕ) (l : List (ℕ × ℕ × ℕ)) (a : Cell) : Bool :=
  let rw := 2 ^ (c.w * c.n)
  loopP c a (c.H * c.ones) (2 ^ (c.w * (c.n * c.J * c.D1))) (2 ^ (c.w * (c.n * c.J))) rw (2 ^ c.s) rw (2 ^ (c.w - 1) * c.R0)
    (2 * (ulps c a B1 B2 * l.length * a.U) * c.R0) (cst0 c a) (cst1 c a) l Y0 Y0
end Tuning
