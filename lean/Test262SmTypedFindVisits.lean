import Test262SmTypedFindColumns
import Test262TypedCallbackGate
import ObjectTypedCallback

/-!
Connect the generic traversal to the emitted invocation and each indexed memory read. Quantify over heaps, accessor callbacks and every admissible concrete snapshot. Pure callbacks preserve the entire store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedVisits
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs)
open SmTypedShell (order)

open ArrayCallback (Invocation Progress Trail)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayStates (callbackId)
open SmTypedData (Admitted Constructed physical construct floats selected)

abbrev Fn := Invocation → V

def getter (xs : Column) (_ : Store) (i : Nat) := (atIndex xs i).map Value.primitive

def plan (xs : Column) (m : ArrayCallback.Method) (f : Fn) (arg : Option V) : Plan Unit :=
  ⟨⟨getter xs,fun h call => some (.normal (f call),h),fun _ _ _ => none⟩,
    m,targetId,callbackId,arg,xs.length,0⟩

structure Frame (xs : Column) (m : ArrayCallback.Method) (f : Fn)
    (arg : Option V) (e : ArrayCallback.Event) : Prop where
  valid : e.index < xs.length
  element : ∃ x, atIndex xs e.index = some x ∧ e.slot = .normal (some (.primitive x)) ∧
    e.call = some ⟨.object callbackId,arg.getD .undef,[.primitive x,num e.index,target]⟩ ∧
    ∀ a, TypedSearch.Stored a xs → ∀ (call : Calls Unit) (h : Store) fuel,
      TypedArrayIndex.fetch call a h (Assign.indexKey e.index) target fuel =
        some (.normal (.primitive x),h)

theorem frame (small : xs.length ≤ 10) (ordinary : m.folds = false)
    (run : Traversal (plan xs m f arg) h s i out) (mem : e ∈ out.events) :
    Frame xs m f arg e := by
  obtain ⟨world,pos,state,x,ok,got,rfl⟩ := TypedArrays.Callback.visited run mem
  let q := plan xs m f arg
  have ix : q.index pos < xs.length := TypedArrays.Callback.in_bounds (q:=q) ok
  change (atIndex xs (q.index pos)).map Value.primitive = some x at got
  cases found : atIndex xs (q.index pos) with
  | none => rw [found] at got;cases got
  | some d =>
    rw [found] at got
    have equal : .primitive d = x := Option.some.inj got
    cases equal
    refine ⟨ix,d,found,rfl,?_,?_⟩
    · change q.loop.callFor state (q.index pos) (.primitive d) = _
      unfold ArrayCallback.Loop.callFor
      have simple : q.loop.method.folds = false := ordinary
      rw [simple];rfl
    · intro a stored call heap fuel
      have keyProof := TypedSearch.key_proof (Nat.lt_of_lt_of_le ix small)
      have valid := keyProof.valid a.record _ stored.size ix
      have read := (TypedArrayIndex.present (a:=a) keyProof.canonical valid heap fuel).2.2 call target
      rw [stored.reads _ _ found] at read
      exact read

theorem stable (present : (plan xs m f arg).loop.present h s i x = some (answer,t)) : t = h := by
  let q := plan xs m f arg
  cases tag : q.loop.callFor s i x with
  | none =>
    change q.loop.present h s i x = _ at present
    rw [ArrayCallback.Loop.present,tag] at present
    exact congrArg Prod.snd (Option.some.inj present).symm
  | some invocation =>
    change q.loop.present h s i x = _ at present
    rw [ArrayCallback.Loop.present,tag] at present
    change q.loop.result h s i x (f invocation) = _ at present
    rw [ArrayCallback.Loop.result] at present
    cases m with
    | filter =>
      change (if ArrayCallback.truth (f invocation) then _ else _) = _ at present
      split at present
      · cases present
      · exact congrArg Prod.snd (Option.some.inj present).symm
    | map => cases present
    | _ => exact congrArg Prod.snd (Option.some.inj present).symm

theorem preserved (run : Traversal (plan xs m f arg) h s i out) : out.heap = h := by
  induction run with
  | done => rfl
  | stop _ _ step _ => exact stable step
  | more _ _ step _ _ ih => exact ih.trans (stable step)

def agrees (xs : Column) (m : ArrayCallback.Method) (f : Fn)
    (arg : Option V) (h : Store) (answer : V) :=
  match (plan xs m f arg).run h with
  | some ⟨.normal v,_,_⟩ => HarnessSelf.equal v answer
  | _ => false

structure Executed (xs : Column) (m : ArrayCallback.Method) (f : Fn)
    (arg : Option V) (h : Store) (answer : V) : Prop where
  trace : ∃ out, Traversal (plan xs m f arg) h (plan xs m f arg).loop.begin 0 out ∧
    out.heap = h ∧ out.result = .normal answer ∧ out.events.length ≤ xs.length ∧
    ∀ e ∈ out.events, Frame xs m f arg e

theorem execute (small : xs.length ≤ 10) (ordinary : m.folds = false)
    (hit : agrees xs m f arg h answer = true) : Executed xs m f arg h answer := by
  unfold agrees at hit
  split at hit
  next v heap events run =>
    have equal := (HarnessSelf.same_iff ..).mp hit
    cases equal
    have bound : (plan xs m f arg).length ≤ Arrays.maxLength :=
      Nat.le_trans small (by decide)
    obtain ⟨steps,n⟩ := TypedArrays.Callback.checked bound run
    exact ⟨_,steps,preserved steps,rfl,n,fun _ member => frame small ordinary steps member⟩
  next => cases hit

end JsProof.Test262.SmTypedVisits
