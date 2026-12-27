import Test262PromiseExecutorLex

/-!
Source trials use distinct function declarations, inline constructors, or a pending subclass whose later species constructors delegate to constructorFunction. A single legacy invalid constructor admits an array containing a number only along a path that stops before iterator acquisition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
open PromiseMethod (take)

def named (used : List String) : Reader (Trial × List String) := fun ts => do
  let ⟨.word name,_⟩ :: ts ← take [.word "function"] ts | none
  guard (["fn1","fn2","fn3","fn4","fn5","fn6","fn7","fn8"].contains name &&
    !used.contains name)
  let (code,ts) ← constructorBody ts
  let (d,ts) ← descriptor name ts
  let (catches,ts) ← startCatch ts
  let (op,ts) ← group (← take [.word "Promise",.dot] ts)
  let ts ← take [.dot,.word "call",.lp,.word name,.comma,.lb,.rb,.rp,.semi] ts
  let (text,rest) ← checkpoint (← endCatch catches ts)
  return ((⟨.group op d,.array none,code,catches,some text⟩,name::used),rest)

def inlineTrial : Reader Trial := fun ts => do
  let (catches,ts) ← startCatch ts
  let (op,ts) ← readMethod .missing (← take [.word "Promise",.dot] ts)
  let (code,ts) ← constructorBody (← take [.dot,.word "call",.lp,.word "function"] ts)
  let (actual,ts) ← match op with
    | .group _ _ => do pure (Actual.array none,← take [.comma,.lb,.rb] ts)
    | .direct _ => do pure (Actual.object,← take [.comma,.lc,.rc] ts)
    | .dependent => none
  let (text,rest) ← checkpoint (← endCatch catches (← take [.rp,.semi] ts))
  return (⟨op,actual,code,catches,some text⟩,rest)

def dependentTrial : Reader Trial := fun ts => do
  let (catches,ts) ← startCatch ts
  let (code,ts) ← constructorBody (← take [.word "constructorFunction",.eq,.word "function"] ts)
  let ts ← take [.semi,.word "promise",.dot,.word "then",.lp,.rp,.semi] ts
  let (text,rest) ← checkpoint (← endCatch catches ts)
  return (⟨.dependent,.omitted,code,catches,some text⟩,rest)

def trial (pending first : Bool) (used : List String) : Reader (Trial × List String) :=
  fun ts => do
  let ts ← reset first ts
  if pending then
    let (x,tail) ← dependentTrial ts
    return ((x,used),tail)
  if (take [.word "function"] ts).isSome then return ← named used ts
  let (x,tail) ← inlineTrial ts
  return ((x,used),tail)

def trials (pending : Bool) : Nat → Bool → List String → Reader (List Trial)
  | 0,_,_,_ => none
  | _+1,false,_,[] => some ([],[])
  | n+1,first,used,ts => do
    let ((x,names),ts) ← trial pending first used ts
    let (more,tail) ← trials pending n false names ts
    return (x::more,tail)

def zero : Reader File := fun ts => do
  let ⟨.word name,_⟩ :: ts ← take [.word "function"] ts | none
  let (code,ts) ← match name with
    | "ZeroArgConstructor" => do
      let tail ← take [.lp,.rp,.lc,.rc] ts
      pure ([],tail)
    | "BadPromiseConstructor" => do
      let tail ← take [.lp,.word "f",.rp,.lc,.word "f",.lp,.word "undefined",.comma,
        .word "undefined",.rp,.semi,.rc] ts
      pure ([Instruction.invoke (.both .undef .undef)],tail)
    | _ => none
  let (true,ts) ← startCatch ts | none
  let (op,ts) ← readMethod .missing (← take [.word "Promise",.dot] ts)
  let ts ← take [.dot,.word "call",.lp,.word name,.comma] ts
  let (arg,ts) ← match op,ts with
    | .group ..,⟨.lb,_⟩ :: ⟨.rb,_⟩ :: tail => some (Actual.array none,tail)
    | .group ..,⟨.lb,_⟩ :: ⟨.number n,_⟩ :: ⟨.rb,_⟩ :: tail => some (Actual.array (some n),tail)
    | .direct _,⟨.number n,_⟩ :: tail => some (Actual.number n,tail)
    | _,_ => none
  return (⟨false,[⟨op,arg,code,true,none⟩]⟩,← endCatch true (← take [.rp,.semi] ts))

def readFile : Reader File
  | ts@(⟨.word "function",_⟩ :: _) => zero ts
  | ts => do
    let init := dependentInit ts
    let (xs,tail) ← trials init.isSome 9 true [] (init.getD ts)
    return (⟨init.isSome,xs⟩,tail)

def parse (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  return f

theorem parse_iff {ts : Tokens} {f : File} :
    parse ts = some f ↔ readFile ts = some (f,[]) := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil => cases ok; exact read
  · intro read
    rw [read]
    rfl

end JsProof.Test262.PromiseExecutor
