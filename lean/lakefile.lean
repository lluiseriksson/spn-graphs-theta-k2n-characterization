import Lake
open Lake DSL

package «SpnGraphs» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «SpnGraphs» where
  roots := #[`SpnGraphs, `AuditAxioms]
