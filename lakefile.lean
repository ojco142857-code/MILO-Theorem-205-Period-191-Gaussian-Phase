import Lake
open Lake DSL

package «Teorema205Period191» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema205Period191» where
  roots := #[`Teorema205Period191, `Teorema205Period191Verificado]
