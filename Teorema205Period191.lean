import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MILO.CierreFamilia_5a_17_661.Bloque1

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)
def gn {R : Type*} [CommRing R] (z : G R) : G R := (-z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

theorem gm_assoc {R : Type*} [CommRing R] (x y z : G R) :
    gm (gm x y) z = gm x (gm y z) := by
  apply Prod.ext <;> simp [gm] <;> ring

theorem gp_add {R : Type*} [CommRing R] (z : G R) (a b : Nat) :
    gp z (a + b) = gm (gp z a) (gp z b) := by
  induction b with
  | zero => simp [gp, gm]
  | succ b ih =>
    change gm (gp z (a + b)) z = gm (gp z a) (gm (gp z b) z)
    rw [ih, gm_assoc]

theorem gp_mul_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z (T * n) = (1, 0) := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [Nat.mul_succ, gp_add, ih, hT]
    simp [gm]

theorem gp_mod_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z n = gp z (n % T) := by
  calc
    gp z n = gp z (n % T + T * (n / T)) :=
      congrArg (gp z) (Nat.mod_add_div n T).symm
    _ = gm (gp z (n % T)) (gp z (T * (n / T))) := gp_add z _ _
    _ = gp z (n % T) := by rw [gp_mul_period z T (n / T) hT]; simp [gm]

def h5_191 : G (ZMod 191) := (15, 106)

/-- Extracto fiel del Teorema #205 del Índice Maestro de MILO
    (`FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean`, línea 93, Código `#1`):
    semiperíodo exacto `8` y período `16` de la fase gaussiana `h5_191 = (15, 106)` en `(ZMod 191)[i]`. -/
theorem period191 : gp h5_191 8 = (-1, 0) ∧ gp h5_191 16 = (1, 0) := by decide

#print axioms period191

end MILO.CierreFamilia_5a_17_661.Bloque1
