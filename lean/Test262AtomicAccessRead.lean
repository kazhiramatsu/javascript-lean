import Test262AtomicAccessSyntax

/-!
Parse all callbacks and helper selections. The filtering function and thrower enforce restricted line breaks. The ordinary and BigInt constructors preserve the filter argument positions and the explicit sibling ArrayBuffer binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AsyncFromSync (take textToken tight)

def passOnly (t : Tokens) :=
  take [.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi] t

def thrower : Read Slot := fun t => do
  let ⟨.word name,_⟩::t ← varConst t | none
  let s ← slotName name
  let t ← take [.eq,.lc,.word "valueOf",.lp,.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
  let t := match t with | ⟨.str _,_⟩::more => more | _ => t
  pure (s,← take [.rp,.semi,.rc,.rc,.semi] t)

def eight (t : Tokens) : Option Tokens := do
  let t ← take [.lb,.word "Int8Array",.comma,.word "Uint8Array",.comma] t
  let t ← take [.word "Int16Array",.comma,.word "Uint16Array",.comma] t
  let t ← take [.word "Uint32Array",.comma,.word "Uint8ClampedArray",.comma] t
  take [.word "Float32Array",.comma,.word "Float64Array",.rb,.semi] t

def filtered (t : Tokens) : Option Tokens := do
  let t ← take [.word "typedArrayConstructors",.dot,.word "filter",.lp] t
  let t ← take [.word "function",.lp,.word "TA",.rp,.lc,.word "return"] t
  let t ← take [.word "TA",.word "!==",.word "Int32Array",.semi] (← tight t)
  take [.rc,.rp,.semi] t

def loop (name listName : String) (t : Tokens) : Option Tokens := do
  let t ← varConst (← take [.word "for",.lp] t)
  take [.word name,.word "of",.word listName,.rp,.lc] t

def declaration (async : Bool) (t : Tokens) : Option (Roster × String × Tokens) := do
  match t with
  | ⟨.word "for",_⟩::_ =>
    let t ← loop "badArrayType" "nonAtomicsFriendlyTypedArrayConstructors" t
    pure (.nonInteger,"badArrayType",t)
  | _ =>
    let list := if async then "nonSharedArrayTypes" else "badArrayTypes"
    let name := if async then "nonSharedArrayType" else "badArrayType"
    let t ← take [.word list,.eq] (← varConst t)
    let (r,t) ← match t with
      | ⟨.lb,_⟩::_ => do pure (Roster.explicitEight,← eight t)
      | _ => do pure (Roster.nonWaitable,← filtered t)
    pure (r,name,← loop name list t)

def poisonTrial (async : Bool) (slot : Slot) (r : Roster) (name : String) :
    Read Program := fun t => do
  let t ← take [.word "typedArray",.eq,.word "new",.word name,.lp] (← varConst t)
  let t ← take [.word "new",.word "SharedArrayBuffer",.lp,.number 8,.rp,.rp,.semi] t
  let (p,t) ← assertion async r "typedArray" (some slot) t
  pure (p,← take [.rc] t)

def poisoned (async : Bool) : Read Program := fun t => do
  let (slot,t) ← thrower t
  match t with
  | ⟨.word "testWithNonAtomicsFriendlyTypedArrayConstructors",_⟩::more =>
    let t ← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] more
    let (p,t) ← poisonTrial async slot .nonInteger "TA" t
    pure (p,← passOnly t)
  | _ =>
    let (r,name,t) ← declaration async t
    poisonTrial async slot r name t

def indexCalls (async : Bool) (r : Roster) (name : String) : Read Program := fun t => do
  let t ← take [.word "testWithAtomicsOutOfBoundsIndices",.lp,.word "function"] t
  let t ← take [.lp,.word "IdxGen",.rp,.lc] t
  let (p,t) ← assertion async r name none t
  pure (p,← take [.rc,.rp,.semi] t)

def bufferSize (ctor : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "SharedArrayBuffer",.lp,.word ctor,.dot] t
  take [.word "BYTES_PER_ELEMENT",.star] t

def waitViews (async : Bool) : Read Program := fun t => do
  let ⟨.word name,_⟩::t ← take [.word "const"] t | none
  let big := name == "i64a"
  guard (big || name == "i32a")
  let ctor := if big then "BigInt64Array" else "Int32Array"
  let t ← take [.eq,.word "new",.word ctor,.lp] t
  let ⟨.number n,_⟩::t ← bufferSize ctor t | none
  guard (n = 4 ∨ n = 8)
  let r := if big then Roster.wait64 n else Roster.wait32 n
  indexCalls async r name (← take [.rp,.rp,.semi] t)

def constructorHead : Tokens → Option Tokens
  | ⟨.word "TA",_⟩::⟨.arrow,false⟩::t => take [.lc] t
  | t => take [.word "function",.lp,.word "TA",.rp,.lc] t

def selectViews (big : Bool) : Read Roster := fun t => do
  if big then
    pure (.bigViews,← take [.word "testWithBigIntTypedArrayConstructors",.lp] t)
  else
    match t with
    | ⟨.word "testWithAtomicsFriendlyTypedArrayConstructors",_⟩::t =>
      pure (.intWithoutPassthrough,← take [.lp] t)
    | _ =>
      let t ← take [.word "views",.eq,.word "nonClampedIntArrayConstructors"] (← varConst t)
      let t ← take [.dot,.word "slice",.lp,.rp,.semi] t
      pure (.intViews,← take [.word "testWithTypedArrayConstructors",.lp] t)

def ordinaryViews (async : Bool) : Read Program := fun t => do
  let ⟨.word name,_⟩::t ← varConst t | none
  guard (name = "buffer" ∨ name = "sab")
  let t ← take [.eq] t
  let (big,t) ← match bufferSize "Int32Array" t with
    | some t => some (false,t)
    | none => do pure (true,← bufferSize "BigInt64Array" t)
  let t ← take [.number 2,.rp,.semi] t
  let (r,t) ← selectViews big t
  let t ← varLetConst (← constructorHead t)
  let t ← take [.word "view",.eq,.word "new",.word "TA",.lp,.word name,.rp,.semi] t
  let (p,t) ← indexCalls async r "view" t
  let rosterArg := if r = .intViews then "views" else "null"
  pure (p,← passOnly (← take [.rc,.comma,.word rosterArg] t))

def readProgram : Read Program := fun ts => do
  let (a,t) ← prelude ts
  match t with
  | ⟨.word "testWithAtomicsNonViewValues",_⟩::_ => nonView a t
  | _ :: _ :: ⟨.eq,_⟩::⟨.lc,_⟩::_ => poisoned a t
  | _ :: _ :: ⟨.eq,_⟩::⟨.word "new",_⟩::⟨.word "SharedArrayBuffer",_⟩::_ => ordinaryViews a t
  | _ => waitViews a t

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicAccess
