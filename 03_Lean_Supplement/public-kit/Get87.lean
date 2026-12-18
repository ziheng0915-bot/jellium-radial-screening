import Cache.Requests
open Cache IO Hashing Requests System in
def main : IO Unit := CacheM.run do
  let paths := [
    FilePath.mk "Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean",
    FilePath.mk "Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean",
    FilePath.mk "Mathlib/Analysis/Normed/Affine/AddTorsor.lean",
    FilePath.mk "Mathlib/Tactic/Linarith.lean",
    FilePath.mk "Mathlib/Tactic/Ring.lean",
    FilePath.mk "Mathlib/Tactic/NormNum.lean",
    FilePath.mk "Mathlib/Data/Real/Pi/Bounds.lean"]
  let m ← getHashMemo paths.toArray
  let h ← m.filterByFilePaths paths
  let good ← validateCurl
  validateLeanTar
  downloadFiles h false good
  unpackCache h false
