import Test262SmTypedDetach
import Test262TypedSearchConvert
import Test262TypedArrayWriteReadback
import Test262TypedArrayWriteSet

/-!
Create a live fixed length Uint8Array. The same-receiver typed [[Set]] at canonical index 0 performs ToNumber and commits a single write. Prove the physical lane value by decoding those bytes for either native byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSearch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open Values (Datum Number)
open TypedArrayIndex (Snapshot)
open TypedArrays.Search (Invoked run)
open TypedSearch (Stored backing)
open TypedArrayWrite (Layout State)

def req := TypedArraySetup.Request.direct 1
def site := req.layout .uint8 .passthrough

def cell (le : Bool) : Layout := ⟨TypedArrayStates.targetId,site.view,le⟩
def empty (h : Store) : State Unit := ⟨.live 1,DataViews.zeros,h⟩

structure Fresh (le : Bool) (h : Store) : Prop where
  constructed : TypedArraySetup.Built req .uint8 .passthrough
  live : (cell le).record (empty h) = site.record (.live (req.capacity .uint8))
  size : ((cell le).record (empty h)).length = some 1
  zero : ((cell le).snapshot (empty h)).value 0 = .primitive (.number .posZero)

theorem fresh (le : Bool) (h : Store) : Fresh le h := by
  refine ⟨TypedArraySetup.built (flags:=⟨false,false,false⟩) rfl (.head _),rfl,rfl,?_⟩
  cases le <;> rfl

def numberValue (x : Nat) : Datum := .number (.ofNat x)

structure Written (le : Bool) (h : Store) (v : Nat) (y : Datum) (t : State Unit) : Prop where
  before : Fresh le h
  assigned : ∀ hook : TypedArrayWrite.Primitive Unit, ∀ call : Calls Unit,
    TypedArrayWrite.setIndexed hook call (cell le) (empty h) (key "0")
      (.primitive (numberValue v)) TypedArrayStates.target = some (.normal true,t)
  converted : TypedColumn.Converts .uint8 (numberValue v) y
  kept : t.heap = h ∧ t.capacity = .live 1
  column : Stored ((cell le).snapshot t) [y]

theorem written {v y} (cast : TypedColumn.Converts .uint8 (numberValue v) y)
    (le : Bool) (h : Store) : ∃ t, Written le h v y t := by
  have valid : TypedArrayIndex.Valid ((cell le).record (empty h)) .posZero 0 :=
    TypedArrayIndex.valid_iff.mp rfl
  have old := cast
  cases cast with
  | @primitive d word flagged scalar encoded same =>
    let t := TypedArrayWrite.write (cell le) (empty h) 0 word
    have update : TypedArrayWrite.Mutation (cell le) (empty h) .posZero d t :=
      .hit valid encoded
    have read := (update.readback (e:=y) valid).mpr ⟨_,_,encoded,same⟩
    refine ⟨t,fresh le h,?_,old,⟨rfl,rfl⟩,rfl,?_⟩
    · intro hook call
      exact TypedArrayWrite.indexed_iff.mpr ⟨.posZero,(TypedSearch.key_proof (i:=0) (by decide)).canonical,
        .same rfl (.done (.scalar rfl scalar) update)⟩
    · intro i d atI
      cases i with
      | zero => cases atI;exact read
      | succ => cases atI

end JsProof.Test262.SmTypedSearch
