import Lake
open Lake DSL

package K4Stahl

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib K4

@[default_target]
lean_lib FullStahlK4 where
  allowNonModules := true
  roots := #[
    `FullStahlK4,
    `UnconditionalEleven,
    `NoDoubleGap,
    `UnconditionalCap,
    `FiniteAudit,
    `Main
  ]
