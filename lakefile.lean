import Lake
open Lake DSL

-- Using this assumes that each dependency has a tag of the form `v4.X.0`.
def leanVersion : String := s!"v{Lean.versionString}"

/--
Use the GameServer from a `leangame` folder lying next to the game on your local computer.
Activated with `lake update -R -Kleangame.local --keep-toolchain`.
-/
def LocalGameServer : Dependency := {
  name := `GameServer
  scope := "hhu-adam"
  src? := DependencySrc.path "../leangame/server/lean"
  version := .none
  opts := ∅
}

/--
Use the GameServer version from github.
Deactivate local version with `lake update -R`.
-/
def RemoteGameServer : Dependency := {
  name := `GameServer
  scope := "hhu-adam"
  src? := DependencySrc.git "https://github.com/hhu-adam/GameServer.git" leanVersion .none
  version := .git leanVersion
  opts := ∅
}

/-
Choose GameServer dependency depending on whether `-Kleangame.local` has been passed to `lake`.
-/
open Lean in
#eval (do
  let gameServerName := if get_config? leangame.local |>.isSome then
      ``LocalGameServer
    else
      ``RemoteGameServer
  modifyEnv (fun env => Lake.packageDepAttr.ext.addEntry env gameServerName)
  : Elab.Command.CommandElabM Unit)

/-!
# USER DEPENDENCIES
-/

require "leanprover-community" / mathlib @ git leanVersion

/-!
# PACKAGE CONFIGURATION
-/
package Game where
  /- Used in all cases. -/
  leanOptions := #[
    /- linter warnings might block the player. (IMPORTANT) -/
    ⟨`linter.all, false⟩,
    /- to display the values of let declarations, like `:= 42` (IMPORTANT)  -/
    ⟨`pp.showLetValues, true⟩,
    /- make all assumptions always accessible. -/
    ⟨`tactic.hygienic, false⟩]
  /- Used when calling `lake build`. -/
  moreLeanArgs := #[
    "-Dtrace.debug=false"]
  /- Used when opening a file in VSCode or when playing the game. -/
  moreServerOptions := #[
    ⟨`trace.debug, true⟩]

/-- Non-Lean build targets: if the content of `images/` or `.i18n/config.json` changed,
then we need to force `lake` to rebuild instead of replay. -/
target makeGameInputs pkg : Unit := do
  let imagesDir := pkg.dir / "images"
  let imagesJob ← if ← imagesDir.isDir then
      inputDir imagesDir (text := false) (fun _ => true)
    else
      pure (Job.pure #[])

  let i18nConfig := pkg.dir / ".i18n" / "config.json"
  let configJob ← if ← i18nConfig.pathExists then
      inputTextFile i18nConfig
    else
      pure (Job.pure i18nConfig)

  return imagesJob.mix configJob

/-- Note: changes to any target in `needs` cause the entire game to be rebuilt. -/
@[default_target]
lean_lib Game where
  needs := #[
    /- The library `GameServer` is not imported by the game, but needed to run it. -/
    `@GameServer/GameServer,
    `@/makeGameInputs]
