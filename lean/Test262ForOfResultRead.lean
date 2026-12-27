import Test262ForOfResultSequence

/-!
The cache test must install a configurable getter before entering
the loop and redefine it in the body. The separate failure grammar
requires a fresh declared loop variable and an exact TypeError check
for every failed synchronous iterator acquisition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def defineNext (ts : Tokens) : Option Tokens := do
  take [.word "iterator",.comma,.str (ascii "next"),.comma,.lc,.word "get"]
    (← descriptor ts)

def cache (ts : Tokens) : Option (List Task) := do
  let ts ← declaration "iterator" ts
  let ts ← initializeVar "iterationCount" (.number 0) ts
  let ts ← initializeVar "loadNextCount" (.number 0) ts
  let ts ← take [.word "iterator",.semi,.rc,.semi] (← ret (← iteratorMethod ts))
  let ts ← take [.word "function",.word "next",.lp,.rp,.lc,.word "if",
    .lp,.word "iterationCount",.rp] ts
  let ts ← take [.lc,.word "done",.colon,.word "true",.rc,.semi] (← ret ts)
  let ts ← take [.lc,.word "value",.colon] (← ret ts)
  let (v,ts) ← smallNumber ts
  let ts ← take [.comma,.word "done",.colon,.word "false",.rc,.semi,.rc] ts
  let ts ← take [.lp,.rp,.lc] (← defineNext ts)
  let ts ← ret (← increment "loadNextCount" ts)
  let ts ← take [.word "next",.semi,.rc,.comma,.word "configurable",.colon,
    .word "true",.rc,.rp,.semi] ts
  let (test,ts) ← assertion "x" (← head "x" "iterable" ts)
  let ts ← take ([.colon] ++ phrase) (← defineNext ts)
  let (error,ts) ← poison ts
  let ts ← take [.rc,.rc,.rp,.semi] ts
  let ts ← take [.rc] (← increment "iterationCount" ts)
  let (iterations,ts) ← assertion "iterationCount" ts
  let (loads,[]) ← assertion "loadNextCount" ts | none
  pure [.loop ⟨.getter (.conditional (.num v)),final,
    .compare test (some error),.cache iterations loads⟩]

def invalidHead : Reader Head
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.object,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "false",_⟩ :: ts => some (.boolean false,ts)
  | ⟨.word "true",_⟩ :: ts => some (.boolean true,ts)
  | ts => do
    let (n,tail) ← smallNumber ts
    pure (.number n,tail)

def headErrors : Nat → Tokens → Option (List Task)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ts ← take [.word "for",.lp,.word "x",.word "of"] (← expectError ts)
    let (x,ts) ← invalidHead ts
    let ts ← take [.rp,.lc,.rc,.rc,.rp,.semi] ts
    pure (.headError x :: (← headErrors n ts))

def hasCheck : Task → Bool
  | .loop ⟨_,_,_,.noChecks⟩ => false
  | _ => true

private def program (ts : Tokens) : Option (List Task) := do
  match take [.word "var",.word "x",.semi] ts with
    | some more => headErrors more.length more
    | none =>
      let ts ← declaration "iterable" ts
      match take [.word "var",.word "iterator"] ts with
      | some _ => cache ts
      | none =>
        match take [.word "var",.word "nextResult"] ts with
        | some _ => proxyIterator ts
        | none =>
          let (declared,ts) ← repeatedSetup ts
          repeated ts.length declared ts

def read (ts : Tokens) : Option (List Task) := do
  let cases ← program ts
  guard (cases.any hasCheck)
  pure cases

theorem nonempty {ts cases} (ok : read ts = some cases) : cases.any hasCheck = true := by
  rw [read] at ok
  obtain ⟨tasks,_,ok⟩ := GeneratorMeta.unpack ok
  cases h : tasks.any hasCheck <;> rw [h] at ok <;> cases ok
  exact h

end JsProof.Test262.ForOf.ResultAccess
