import Test262BufferSurfaceConstructor

/-!
Keep the method name, its expected spelling, the receiver path, the arity and the helper profile distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSurface
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)
open BufferBrand (proto callee initial field)
open JsProof.Test262.GeneratorMeta (Store V poisonCall unpack repack guarded writeCheck deleteCheck)

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take ascii)

inductive Program where
  | getter (title : Text) (arity : Nat)
  | method (method : Method) (title : Text) (arity : Nat)
  | construct (method : Method) (size : Nat)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .construct .. => true
  | _ => false

def run (_mode : Bool) : Program → Option Store
  | .getter name arity => accessor name arity
  | .method m name arity => if m = .getter then none else callable m name arity
  | .construct m size => reject m size

def Runs (_mode : Bool) (p : Program) (t : Store) : Prop :=
  match p with
  | .getter name arity => AccessorProbe name arity t
  | .method m name arity => m ≠ .getter ∧ CallableProbe m name arity t
  | .construct m size => Rejected m size t

theorem run_iff : run mode p = some t ↔ Runs mode p t := by
  cases p with
  | getter => exact accessor_iff
  | construct => exact reject_iff
  | method m name n =>
    rw [run,Runs]
    split
    · rename_i eq
      exact ⟨fun h => (by cases h),fun ⟨h,_⟩ => (h eq).elim⟩
    · rename_i ne
      exact ⟨fun h => ⟨ne,callable_iff.mp h⟩,fun h => callable_iff.mpr h.2⟩

theorem Runs.uniform {mode p t} (ok : Runs mode p t) (other : Bool) :
    Runs other p t := ok

abbrev lex := BufferSlots.lex

namespace Read

def prototype : List Lexeme := [.word "ArrayBuffer",.dot,.word "prototype"]

def get (ts : Tokens) : Option Program := do
  let ⟨.str title,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "length",_⟩ ::
      ⟨.colon,_⟩ :: ⟨.number n,_⟩ :: r ← take
    ([.word "verifyPrimordialAccessorProperty",.lp] ++ prototype ++
      [.comma,.str (ascii "immutable"),.comma,.lc,.word "get",.colon,.lc,.word "name",.colon]) ts
    | none
  let [] ← take [.rc,.comma,.word "set",.colon,.word "undefined",.comma,.rc,.comma,.lc,
    .word "label",.colon,.str (ascii "ArrayBuffer.prototype.immutable"),.rc,.rp,.semi] r | none
  return .getter title n

def method (name : Text) : Option Method :=
  if name = ascii "sliceToImmutable" then some .slice
  else if name = ascii "transferToImmutable" then some .transfer else none

def prop (ts : Tokens) : Option Program := do
  let ⟨.str name,_⟩ :: ⟨.comma,_⟩ :: ⟨.str title,_⟩ :: ⟨.comma,_⟩ ::
      ⟨.number n,_⟩ :: r ← take
    ([.word "verifyPrimordialCallableProperty",.lp] ++ prototype ++ [.comma]) ts | none
  let [] ← take [.rp,.semi] r | none
  return .method (← method name) title n

def construct (ts : Tokens) : Option Program := do
  let ⟨.word x,_⟩ :: r ← take ([.word "assert",.lp,.bang,.word "isConstructor",.lp] ++
    prototype ++ [.dot]) ts | none
  let m ← method (ascii x)
  let ⟨.number n,_⟩ :: r ← take [.rp,.comma,
    .str (ascii ("ArrayBuffer.prototype." ++ m.name ++ " is not a constructor")),.rp,.semi,
    .word "var",.word "arrayBuffer",.eq,.word "new",.word "ArrayBuffer",.lp] r | none
  guard (n ≤ 65536)
  let [] ← take [.rp,.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "new",.word "arrayBuffer",.dot,.word m.name,
    .lp,.rp,.semi,.rc,.rp,.semi] r | none
  return .construct m n

end Read

def parse (ts : Tokens) : Option Program := Read.get ts <|> Read.prop ts <|> Read.construct ts

end JsProof.Test262.BufferSurface
