import Test262TemporalMonthCapRead

/-!
Read the maximum, the application of overflow and the negative case
as one block. Leap-month loops also compare the successful results.
The final short month has its own code and reference-year arguments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take arrow string)
open TemporalMerge.Parser (monthCode unsigned)

def reference (k : Kind) (early : Bool) : Words :=
  match k with
  | .regular => [.comma,.number 1972]
  | .lunar => if early then [.comma,.number 1972] else [.comma,.word "referenceYear30"]
  | .pairs _ => if early then [] else [.comma,.word "referenceYear30"]
  | _ => []

def ordinary (k : Kind) (id : String) (d : Nat) (msg : String) (early : Bool) (ts : Tokens) :
    Option Tokens := do
  let t ← declareCall false id (bag false [.number d]) .implicit ts
  helper false id (.number d) (mark ("${monthCode}-" ++ msg)) (reference k early) t

def regular (k : Kind) (d : Nat) (ts : Tokens) : Option Tokens := do
  let t ← ordinary k "pmd" 1 "01" true (← beginLoop k ts)
  let t ← if k = .lunar then ordinary k "pmd29" 29 "29" true t else some t
  -- A group uses a reused "-31" message even in its thirty-day loop.
  -- Both the supplied day and the expected day are still parsed as d.
  let msg := if k = .group 30 then "31" else toString d
  let t ← ordinary k ("pmd" ++ toString d) d msg false t
  let t ← declareCall false "constrained" (bag false [.number (d+1)]) k.mode t
  let msg := if k = .lunar then "${monthCode}-31 constrained"
    else "day " ++ toString (d+1) ++ " should be constrained to " ++ toString d ++ " for ${monthCode}"
  let t ← helper false "constrained" (.number d) (mark msg) (reference k false) t
  let msg := "${monthCode} with day " ++ toString (d+1) ++ " should throw with reject overflow"
  take [.rc] (← rejectOver false [.number (d+1)] [.comma,mark msg] t)

def leap (named : Bool) (ts : Tokens) : Option Tokens := do
  let k := Kind.leap named
  let t ← if named then take [.word "const",.word "day",.eq,.number 30,.semi] ts else some ts
  let t ← beginLoop k t
  let d := if named then Runtime.Lexeme.word "day" else .number 30
  let ref := [Runtime.Lexeme.comma,.word "referenceYear"]
  let hi := if named then [d,.plus,.number 1] else [.number 31]
  let t ← declareCall named "pmd" (bag false (if named then [] else [d])) .implicit t
  let t ← helper false "pmd" d (if named then .word "monthCode" else mark "${monthCode}-30") ref t
  let t ← declareCall named "constrain" (bag false hi) k.mode t
  let t ← helper false "constrain" d (mark "${monthCode} (constrained)") ref t
  take [.rc] (← rejectOver false hi [] (← compare t))

def extra (ts : Tokens) : Option Tokens := do
  let ref := [Runtime.Lexeme.comma,.number 1971]
  let t ← declareCall false "pmdM13Day6" (bag true [.number 6]) .implicit ts
  let t ← helper true "pmdM13Day6" (.number 6) (.str (ascii "M13-06")) ref t
  let t ← declareCall false "constrained" (bag true [.number 7]) .constrain t
  let t ← helper true "constrained" (.number 6)
    (.str (ascii "day 7 should be constrained to 6 for M13")) ref t
  rejectOver true [.number 7] [.comma,.str (ascii "M13 with day 7 should throw with reject overflow")] t

end JsProof.Test262.TemporalMonthCap
