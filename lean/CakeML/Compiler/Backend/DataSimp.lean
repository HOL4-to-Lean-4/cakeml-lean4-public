import CakeML.Compiler.Backend.DataLang

namespace data_simp
open dataLang

/- HOL4:
  pSeq c1 c2 =
    if c2 = Skip then c1 else Seq c1 c2
-/
def pSeq (c1 : prog) : prog → prog
  | .Skip => c1
  | c2 => .Seq c1 c2

/- HOL4:
  (simp Skip c = c) /\
  (simp (Return n) c = Return n) /\
  (simp (Raise n) c = Raise n) /\
  (simp (Seq c1 c2) c = simp c1 (simp c2 c)) /\
  (simp (If n c2 c3) c =
     pSeq (If n (simp c2 Skip) (simp c3 Skip)) c) /\
  (simp (Call ret dest args (SOME (v,handler))) c =
     pSeq (Call ret dest args (SOME (v,simp handler Skip))) c) /\
  (simp c1 c2 = pSeq c1 c2)
-/
def simp : prog → prog → prog
  | .Skip, c => c
  | .Return n, _ => .Return n
  | .Raise n, _ => .Raise n
  | .Seq c1 c2, c => simp c1 (simp c2 c)
  | .If n c2 c3, c => pSeq (.If n (simp c2 .Skip) (simp c3 .Skip)) c
  | .Call ret dest args (some (v, handler)), c =>
      pSeq (.Call ret dest args (some (v, simp handler .Skip))) c
  | c1, c2 => pSeq c1 c2

end data_simp
