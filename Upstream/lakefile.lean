import Lake
open Lake DSL

package KPZBoundary where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0-rc2"

-- Keep the upstream module names. Lake searches libraries within a package
-- in reverse declaration order, so the DOV snapshot wins on shared modules.
lean_lib Boundary where
  srcDir := "KPZ"
  roots := #[`GaussianAnalysis, `PathLaws, `KPZHorizon, `ErgodicTheory, `RandomWalk]

def dovDir : System.FilePath := "KPZ-directed-landscape" / "contrib" / "DirectedLandscapeDOV"

private def dovFiles : String := run_io
  IO.Process.run {
    cmd := "git"
    args := #["ls-tree", "-r", "--name-only", "HEAD", "--",
      "GaussianAnalysis", "ErgodicTheory", "RandomWalk", "PathLaws"]
    cwd := some (__dir__ / dovDir)
  }

def dovModules : Array Lean.Name :=
  (dovFiles.splitOn "\n").toArray.filterMap fun line => do
    let path := line.trimAscii.toString
    guard (path.endsWith ".lean")
    return ((path.dropEnd 5).toString.replace "/" ".").toName

lean_lib DOV where
  srcDir := dovDir
  roots := #[]
  globs := dovModules.map Glob.one
