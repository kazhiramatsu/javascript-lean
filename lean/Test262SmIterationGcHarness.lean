import Test262SmIterationGcFactories

/-!
Read the complete TestGenerator helper, including j < i and the post-completion check. For j strictly below the injection point i, equality with length-1 is impossible. This justifies the false done bit on the prefix in faults.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open SmGeneratorSyntax (directive)

def beginFn (s : String) (args : List Lexeme) :=
  take ([.word "function",.word s,.lp] ++ args ++ [.rp,.lc])

def fnCall (s : String) (args : List Lexeme) :=
  stmt ([.word s,.lp] ++ args ++ [.rp])

def nextCheck (name : String) (v : Lexeme) :=
  fnCall name [.word "iter",.comma,v]

def doneCheck := nextCheck "assertIteratorDone" (.word "undefined")
def assignIter (fn : String) := stmt [.word "var",.word "iter",.eq,.word fn,.lp,.rp]
def iteratorStart := take [.word "function",.star,.word "g",.lp,.rp,.lc]

def simpleYield (xs : List Lexeme) (ts : Tokens) := do stmt xs (← afterWord "yield" ts)

def prelude (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "GeneratorFunction",.eq,.lp,.word "function",.star,.lp,.rp,.lc] ts
  let t ← stmt [.rc,.rp,.dot,.word "constructor"] (← simpleYield [.number 1] t)
  let n := "TestGeneratorResultPrototype"
  let t ← iteratorStart (← beginFn n [] t)
  let t ← assignIter "g" (← take [.rc] (← simpleYield [.number 1] t))
  let t ← nextCheck "assertIteratorNext" (.number 1) t
  fnCall n [] (← take [.rc] (← doneCheck (← doneCheck t)))

def firstChecks : History :=
  [⟨.next .undef,.result (num 1) false⟩,finalNext,finalNext]

theorem first_script : Both (sequence [num 1] halt) firstChecks 0 :=
  run_iff.mp rfl

def forStart (name : String) (cap : List Lexeme) (ts : Tokens) : Option Tokens := do
  let i := Lexeme.word name
  increment (← take ([.word "for",.lp,.word "var",i,.eq,.number 0,.semi,i,lt] ++ cap ++ [.semi,i]) ts)

def plain := "expected_values_for_next"
def supplied := "expected_values_for_send"

def forExpected (values : String) := forStart "i" [.word values,.dot,.word "length"]

def resultAt (send : Bool) (xs idx : String) :=
  let input := if send then [Lexeme.word "send_val"] else []
  fnCall "assertIteratorResult" ([.word "iter",.dot,.word "next",.lp] ++ input ++
    [.rp,.comma,.word xs,.lb,.word idx,.rb,.comma,.word idx,eq,.word xs,.dot,.word "length",
      .minus,.number 1])

def loop (send : Bool) (ts : Tokens) : Option Tokens := do
  let name := if send then "testSend" else "testNext"
  let xs := if send then supplied else plain
  let t ← assignIter "thunk" (← beginFn name [.word "thunk"] ts)
  let t ← resultAt send xs "i" (← forExpected xs t)
  take [.rc] (← doneCheck (← take [.rc] t))

def throwsStart (name : String) := take [.word "assert",.dot,.word "throws",.lp,.word name,
  .comma,.word "function",.lp,.rp,.lc,.word "iter",.dot]

def throwsEnd (ts : Tokens) := do stmt [.rc,.rp] (← AsyncFromSync.finish ts)

def throwLoop (ts : Tokens) : Option Tokens := do
  let t ← forExpected plain (← beginFn "testThrow" [.word "thunk"] ts)
  let t ← forStart "j" [.word "i"] (← assignIter "thunk" t)
  let t ← resultAt false plain "j" t
  let t ← stmt [.rc,.word "var",.word "Sentinel",.eq,.word "function",.lp,.rp,.lc,.rc] t
  let t ← take [.word "throw",.lp,.word "new",.word "Sentinel",.rp] (← throwsStart "Sentinel" t)
  take [.rc,.rc] (← doneCheck (← throwsEnd t))

def forwardedCall (name : String) (via : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word name,.lp,.word "function"] ts
  let t ← if via then take [.star] t else some t
  let t ← afterWord "return" (← take [.lp,.rp,.lc] t)
  let t ← if via then do take [.star] (← afterWord "yield" t) else some t
  stmt [.rc,.rp] (← fnCall "g" [] t)

def three (via : Bool) (ts : Tokens) := do
  forwardedCall "testThrow" via (← forwardedCall "testSend" via (← forwardedCall "testNext" via ts))

def helper (ts : Tokens) : Option Tokens := do
  let t ← beginFn "TestGenerator" [.word "g",.comma,.word plain,.comma,.word "send_val",
    .comma,.word supplied] ts
  let t ← throwLoop (← loop true (← loop false t))
  let t ← fnCall "testNext" [.word "g"] t
  let t ← fnCall "testThrow" [.word "g"] (← fnCall "testSend" [.word "g"] t)
  let t ← take [.word "if",.lp,.word "g",.word "instanceof",.word "GeneratorFunction",.rp,.lc]
    (← three true t)
  take [.rc,.rc] (← three false t)

theorem proper_prefix {j i len : Nat} (inside : j < i) (prior : i < len) :
    j ≠ len - 1 := by
  have a : i ≤ len - 1 := Nat.le_sub_one_of_lt prior
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le inside a)

end JsProof.Test262.SmIterationGc
