import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Teorema205Period191

namespace MILO.Teorema205

open MILO.CierreFamilia_5a_17_661.Bloque1

/-!
# Teorema #205 de MILO (`period191`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor de `period191`
(`FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean`, línea 93, Código `#1`):

1. `normalizacion_y_norma_unitaria_h5_191`: origen gaussiano `25 * h5_191 = (1 + 2i)^4 (mod 191)`,
   norma unitaria `15^2 + 106^2 = 1 (mod 191)` e inverso por conjugación `gm h5_191 (gc h5_191) = (1, 0)`.
2. `orden_exacto_16_y_semiperiodo_8_h5_191`: certificación de que `16` es el orden multiplicativo
   exacto de `h5_191` en `(ZMod 191)[i]` y `8` es su semiperíodo mínimo exacto.
3. `reduccion_universal_mod16_y_mod8_con_signo`: colapso de todo exponente `a : ℕ` a `16` fases
   (`a % 16`), a `8` fases con signo (`a % 8`), e inversión exacta de signo `gp h5_191 (a + 8) = gn (gp h5_191 a)`.
4. `preservacion_norma_unitaria_toda_potencia_191`: por inducción sobre `a : ℕ`, toda potencia
   `gp h5_191 a` pertenece al círculo unitario `U_1(ZMod 191)` (`x^2 + y^2 = 1`).
5. `necesidad_y_contraste_semiperiodo_205`: contraste con `gp h5_191 4` (raíz cuarta primitiva `±i`),
   contraste con `h5_7 = (0, 1)` módulo `7` (semiperíodo `2`, período `4`) y distinción de la órbita de `8` clases.
-/

/-! ### Motor 1: Origen gaussiano y norma unitaria de `h5_191 = (15, 106)` -/

theorem normalizacion_y_norma_unitaria_h5_191 :
    gm h5_191 (25, 0) = gp (1, 2) 4 ∧
    h5_191.1 ^ 2 + h5_191.2 ^ 2 = (1 : ZMod 191) ∧
    gm h5_191 (gc h5_191) = (1, 0) := by
  decide

/-! ### Motor 2: Orden multiplicativo exacto `16` y semiperíodo mínimo exacto `8` -/

private lemma gp_h5_191_4 : gp h5_191 4 = (0, 190) := by decide

private lemma gp_h5_191_eq_table (k : Fin 8) :
    gp h5_191 k.val =
      match k.val with
      | 0 => (1, 0)
      | 1 => (15, 106)
      | 2 => (67, 124)
      | 3 => (85, 176)
      | 4 => (0, 190)
      | 5 => (106, 176)
      | 6 => (124, 124)
      | _ => (176, 106) := by
  fin_cases k <;> decide

theorem orden_exacto_16_y_semiperiodo_8_h5_191 :
    (∀ k : Fin 16, k.val ≠ 0 → gp h5_191 k.val ≠ (1, 0)) ∧
    (∀ k : Fin 8, gp h5_191 k.val ≠ (-1, 0)) ∧
    (gp h5_191 4 = (0, 1) ∨ gp h5_191 4 = (0, -1)) := by
  have hlt8 : ∀ k : Fin 8, gp h5_191 k.val ≠ (-1, 0) := by
    intro k
    rw [gp_h5_191_eq_table k]
    fin_cases k <;> decide
  refine ⟨?_, hlt8, Or.inr (by rw [gp_h5_191_4]; decide)⟩
  intro k hk0
  by_cases h8 : k.val < 8
  · have h := gp_h5_191_eq_table ⟨k.val, h8⟩
    dsimp at h
    rw [h]
    interval_cases k.val <;> first | exact absurd rfl hk0 | decide
  · have hk_sub : k.val - 8 < 8 := by omega
    have hk_eq : k.val = (k.val - 8) + 8 := by omega
    rw [hk_eq, gp_add, period191.1]
    have h := gp_h5_191_eq_table ⟨k.val - 8, hk_sub⟩
    dsimp at h
    rw [h]
    interval_cases (k.val - 8) <;> decide

/-! ### Motor 3: Reducción universal para todo exponente `a : ℕ` -/

theorem reduccion_universal_mod16_y_mod8_con_signo (a : ℕ) :
    gp h5_191 a = gp h5_191 (a % 16) ∧
    (gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8))) ∧
    gp h5_191 (a + 8) = gn (gp h5_191 a) := by
  have h16 : gp h5_191 a = gp h5_191 (a % 16) :=
    gp_mod_period h5_191 16 a period191.2
  have hshift : gp h5_191 (a + 8) = gn (gp h5_191 a) := by
    rw [gp_add, period191.1]
    apply Prod.ext <;> simp [gm, gn]
  have h8 : gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8)) := by
    rw [h16]
    have hcases : a % 16 = a % 8 ∨ a % 16 = a % 8 + 8 := by omega
    rcases hcases with h | h
    · left; exact congrArg (gp h5_191) h
    · right
      rw [h, gp_add, period191.1]
      apply Prod.ext <;> simp [gm, gn]
  exact ⟨h16, h8, hshift⟩

/-! ### Motor 4: Preservación de la norma unitaria en toda potencia `gp h5_191 a` -/

theorem preservacion_norma_unitaria_toda_potencia_191 (a : ℕ) :
    (gp h5_191 a).1 ^ 2 + (gp h5_191 a).2 ^ 2 = (1 : ZMod 191) ∧
    gm (gp h5_191 a) (gc (gp h5_191 a)) = (1, 0) := by
  have hnorm_base : h5_191.1 ^ 2 + h5_191.2 ^ 2 = (1 : ZMod 191) :=
    normalizacion_y_norma_unitaria_h5_191.2.1
  have hnorm : (gp h5_191 a).1 ^ 2 + (gp h5_191 a).2 ^ 2 = (1 : ZMod 191) := by
    induction a with
    | zero => simp [gp]
    | succ n ih =>
      simp only [gp, gm]
      have hid :
          ((gp h5_191 n).1 * h5_191.1 - (gp h5_191 n).2 * h5_191.2) ^ 2 +
          ((gp h5_191 n).1 * h5_191.2 + (gp h5_191 n).2 * h5_191.1) ^ 2 =
          ((gp h5_191 n).1 ^ 2 + (gp h5_191 n).2 ^ 2) * (h5_191.1 ^ 2 + h5_191.2 ^ 2) := by
        ring
      rw [hid, ih, hnorm_base, mul_one]
  refine ⟨hnorm, ?_⟩
  apply Prod.ext
  · simp only [gm, gc]
    linear_combination hnorm
  · simp only [gm, gc]
    ring

/-! ### Motor 5: Necesidad de semiperíodo `8` y contraste con módulo `7` -/

theorem necesidad_y_contraste_semiperiodo_205 :
    (gp h5_191 4 ≠ (1, 0) ∧ gp h5_191 4 ≠ (-1, 0)) ∧
    (gp ((0, 1) : G (ZMod 7)) 2 = (-1, 0) ∧ gp ((0, 1) : G (ZMod 7)) 4 = (1, 0)) ∧
    (∀ i j : Fin 8, i ≠ j → gp h5_191 i.val ≠ gp h5_191 j.val ∧
      gp h5_191 i.val ≠ gn (gp h5_191 j.val)) := by
  refine ⟨⟨by rw [gp_h5_191_4]; decide, by rw [gp_h5_191_4]; decide⟩,
          ⟨by decide, by decide⟩, ?_⟩
  intro i j hij
  rw [gp_h5_191_eq_table i, gp_h5_191_eq_table j]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-! ### Teorema Maestro del paquete #205 -/

theorem teorema_205_maestro :
    (gp h5_191 8 = (-1, 0) ∧ gp h5_191 16 = (1, 0)) ∧
    (∀ k : Fin 16, k.val ≠ 0 → gp h5_191 k.val ≠ (1, 0)) ∧
    (∀ a : ℕ, gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8))) ∧
    (∀ a : ℕ, (gp h5_191 a).1 ^ 2 + (gp h5_191 a).2 ^ 2 = (1 : ZMod 191)) :=
  ⟨period191,
   orden_exacto_16_y_semiperiodo_8_h5_191.1,
   fun a => (reduccion_universal_mod16_y_mod8_con_signo a).2.1,
   fun a => (preservacion_norma_unitaria_toda_potencia_191 a).1⟩

#print axioms period191
#print axioms normalizacion_y_norma_unitaria_h5_191
#print axioms orden_exacto_16_y_semiperiodo_8_h5_191
#print axioms reduccion_universal_mod16_y_mod8_con_signo
#print axioms preservacion_norma_unitaria_toda_potencia_191
#print axioms necesidad_y_contraste_semiperiodo_205
#print axioms teorema_205_maestro

end MILO.Teorema205
