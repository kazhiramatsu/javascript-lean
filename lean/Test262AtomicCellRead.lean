import Test262AtomicCellSyntax
import Test262AtomicAccessRead

/-!
Read all declarations, callback arguments, source statements, the trailing assertions and the complete helper exclusion list. Under the pinned ES2025 host the helpers with and without the immutable exclusion visit the same eight factories.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)
open AsyncFromSync (take textToken tight)
open AtomicAccess (Read)

def code (name : String) (vars : Env) : Nat → Bool → Read (List Call)
  | 0,_,_ => none
  | fuel+1,_,⟨.word "assert",line⟩::t => do
    let (c,t) ← assertion name vars (⟨.word "assert",line⟩::t)
    let (more,t) ← code name vars fuel true t
    pure (c::more,t)
  | fuel+1,_,⟨.word k,line⟩::t => do
    let t ← take [.eq] (← cell name (⟨.word k,line⟩::t))
    let (v,t) ← term vars t
    let (more,t) ← code name vars fuel false (← take [.semi] t)
    pure (⟨.write false v,.discard⟩::more,t)
  | _+1,true,t => some ([],t)
  | _+1,false,_ => none

def newTyped (t : Tokens) :=
  take [.word "const",.word "i32a",.eq,.word "new",.word "Int32Array",.lp] t

def shared : Read Program := fun t => do
  let t ← match t with
    | ⟨.word "const",_⟩::⟨.word "buffer",_⟩::t => do
      let t ← AtomicAccess.bufferSize "Int32Array" (← take [.eq] t)
      let t ← newTyped (← take [.number 4,.rp,.semi] t)
      take [.word "buffer",.rp,.semi] t
    | _ => do
      let t ← AtomicAccess.bufferSize "Int32Array" (← newTyped t)
      take [.number 4,.rp,.rp,.semi] t
  let (vars,t) ← constants 6 [] t
  let (calls,t) ← code "i32a" vars 18 false t
  pure (⟨.shared,calls⟩,t)

def source : Read Source
  | ⟨.word "testWithAtomicsFriendlyTypedArrayConstructors",_⟩::t => some (.numeric,t)
  | ⟨.word "testWithBigIntTypedArrayConstructors",_⟩::t => some (.bigint,t)
  | _ => none

def createTyped (big : Bool) (t : Tokens) : Option Tokens := do
  let t ← if big then do
    let t ← take [.word "const",.word "buffer",.eq,.word "makeCtorArg"] t
    take [.lp,.number 4,.rp,.semi] t
  else some t
  let t ← take [.word "const",.word "view",.eq,.word "new",.word "TA",.lp] t
  if big then take [.word "buffer",.rp,.semi] t
  else take [.word "makeCtorArg",.lp,.number 4,.rp,.rp,.semi] t

def closeHelper (big : Bool) (t : Tokens) : Option Tokens := do
  match t with
  | ⟨.rp,_⟩::t => take [.semi] t
  | _ =>
    let t ← take [.comma,.word "null"] t
    let t ← if big then take [.comma,.word "null"] t else some t
    take [.comma,.lb,.str (ascii "immutable"),.rb,.rp,.semi] t

def privateBuffer : Read Program := fun t => do
  let (s,t) ← source t
  let t ← take [.lp,.lp,.word "TA",.comma,.word "makeCtorArg",.rp] t
  let t ← take [.arrow,.lc] (← tight t)
  let big := s == .bigint
  let t ← createTyped big t
  let (calls,t) ← code "view" [] 18 false t
  pure (⟨s,calls⟩,← closeHelper big (← take [.rc] t))

def readProgram : Read Program := fun ts =>
  match ts with
  | ⟨.word "const",_⟩::_ => shared ts
  | _ => privateBuffer ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicCell
