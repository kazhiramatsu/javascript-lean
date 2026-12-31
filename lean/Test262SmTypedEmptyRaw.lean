import Test262SmTypedEmptyView

/-!
The second source is a fresh ArrayBuffer, distinct from the first view and its backing. The input observes its own backing slot after ToIndex(undefined) and alignment. An attached zero-length control succeeds even though the earlier donor remains detached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEmpty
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

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


open Buffers (Slots)
open SmTypedSet (config bytesOf)
open TypedArrays (Witness)
open TypedArrays.Region (Constructed run)
abbrev HeapSlots := TypedArrayBrands.Store

def raw (e : Element) (n : Count) := ((config e (size n)).store .detached).next

def stage (e : Element) (n : Count) (slot : Slots) : HeapSlots :=
  ((config e (size n)).store .detached).push (.buffer (capacity slot))

def input (e : Element) (b : Nat) : TypedArrays.Region.Input HeapSlots :=
  ⟨e,b,true,(fun h => (.ok 0,h)),none,fun h => h.load b⟩

def expected (e : Element) (n : Count) : Witness :=
  ⟨(stage e n (block 0)).next,⟨e,raw e n,0,some 0⟩,.live 0⟩

def empty (e : Element) (n : Count) :=
  let h := stage e n (block 0)
  Constructed (input e (raw e n)) h.next h (.ok (expected e n),h)

theorem usable (e : Element) (n : Count) : empty e n := by
  have ok := TypedArrays.Region.Extent.implicit (e:=e) (fixed:=true) (size:=0)
    (start:=0) rfl (Nat.zero_mod _) (Nat.le_refl _)
  rw [Nat.zero_div] at ok
  exact .aligned (start:=0) rfl (Nat.zero_mod _)
    (.omitted rfl (.success (size:=0) rfl ok))

def prepared : Count → Prop
  | none => True
  | some n => DataViews.toIndex (.ofNat n) = .ok n

theorem prepared_of_small {n} (small : size n ≤ 65536) : prepared n := by
  cases n with
  | none => trivial
  | some n => exact DataViews.index_natural (Nat.le_trans small (by decide))

structure Other (e : Element) (n b : Count) : Prop where
  count : prepared b
  fresh : bufferId < targetId ∧ targetId < raw e n
  transfers : Transfer (size b)
  original : (stage e n (block (size b))).load bufferId = .detached
  installed : (stage e n (block (size b))).load (raw e n) = .live (size b)
  preserved : (stage e n (.detached none)).load bufferId = .detached
  donor : (stage e n (.detached none)).slots targetId = some (config e (size n)).view
  allocated : TypedArrays.Entry.Enter (some 10) (.object (raw e n)) (.ok (.input (raw e n)))
  succeedsWhenLive : empty e n
  fails : let h := stage e n (.detached none)
          Constructed (input e (raw e n)) h.next h (.error .detached,h)
  exception : TypedArrays.Region.Fault.detached.error = .typeError

theorem other (e : Element) (n : Count) {b} (small : size b ≤ 65536) : Other e n b := by
  refine ⟨prepared_of_small small,⟨by decide,?_⟩,moved small,rfl,rfl,rfl,rfl,.object,
    usable _ _,?_,rfl⟩
  · change targetId < TypedArrayFamily.firstFresh + 5
    decide
  · exact .aligned (start:=0) rfl (Nat.zero_mod _) (.omitted rfl (.detached rfl))

theorem Other.only {e n b} (ok : Other e n b) {out}
    (alt : Constructed (input e (raw e n)) (stage e n (.detached none)).next
      (stage e n (.detached none)) out) : out = (.error .detached,stage e n (.detached none)) :=
  alt.unique ok.fails

end JsProof.Test262.SmTypedEmpty
