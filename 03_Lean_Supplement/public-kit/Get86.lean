import Cache.Requests
open Cache IO Hashing Requests System in
def main : IO Unit := CacheM.run do
  let paths := [
    FilePath.mk "Mathlib/Data/Fintype/Pi.lean",
    FilePath.mk "Mathlib/MeasureTheory/Measure/MeasureSpace.lean",
    FilePath.mk "Mathlib/Analysis/InnerProductSpace/PiL2.lean",
    FilePath.mk "Mathlib/MeasureTheory/Constructions/BorelSpace/Metric.lean"]
  let m ← getHashMemo paths.toArray
  let h ← m.filterByFilePaths paths
  let good ← validateCurl
  validateLeanTar
  downloadFiles h false good
  unpackCache h false
