import Lake
open Lake DSL

package «jellium» where
  -- Zero external dependencies; targets Lean 4 v4.16.0 offline.

@[default_target]
lean_lib «Jellium» where
  roots := #[`Jellium]
