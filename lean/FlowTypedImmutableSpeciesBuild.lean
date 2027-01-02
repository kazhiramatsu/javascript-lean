import FlowTypedImmutableSpecies
import FlowTypedImmutableSpeciesBefore

/-! Selection performs the holder and @@species getters. A valid
constructor records its request before the return event makes the
slot available to validation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableSpeciesFlow
open TypedImmutableSpecies (Event Method Memory point receiver plan answer filtered collected
  getter rangeOps query cut sliced Before requesting)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Immutable (World Access)
open Flow.Linear (Code effect machine fetch)
open Flow (Runs)
open DataViewFlow (Trace)
open Values (Datum)
open ByteConversions (Column)
open TypedImmutableGate (full)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features Family)
variable {a : Snapshot} {e : Element} {op : Method} {w : World} {f : Factory}
  {h t : Memory} {u v : TypedImmutableSpecies.State} {n : Nat} {x y : Datum} {le : Bool}
  {xs ys : Column} {p : TypedImmutableSpecies.Program}
open TypedImmutableSpecies (ops entered log)
open Objects.TypedArrays.Immutable.Create (Produced)
open Flow.TypedSpecies (Builder ImplementsBuilder)
open Flow.TypedLockedSpecies (produce produced)
variable {access : Access} {out : Objects.Completion Witness}

def construct : Builder TypedImmutableSpecies.State Empty Empty := fun id args =>
  match id,args with
  | 6,.size n => .read fun h =>
      .write {h with extra := entered h.extra n} <|
        .read fun t => .write {t with extra := log t.extra .returned} (.done (.normal (.object 3)))
  | _,_ => .blocked "unsupported constructor"

theorem built (w : World) (e : Element) (n : Nat) :
    ImplementsBuilder machine (ops w e n) construct := by
  intro id args h v t
  rw [Flow.Linear.runs_iff]
  rcases id with _|_|_|_|_|_|_|_ <;> cases args <;> rfl

def execute (a : Snapshot) (w : World) (e : Element) (n : Nat) (op : Method) (access : Access) :=
  produce (ops w e n) (TypedIntrinsic.dispatch getter) (fun _ => w.locked) access construct
    (receiver a) (.size (requesting op))

theorem execute_iff : Trace (execute a w e n op access) h out t ↔
    Produced (ops w e n) (fun _ => w.locked) access (receiver a) (.size (requesting op)) h (out,t) :=
  produced (TypedIntrinsic.dispatches getter) (built w e n)

theorem skipped {A : Type} (rejected : Trace (execute a w e n op .write) h .typeError t)
    (next : Witness → Code Memory (Objects.Completion A)) :
    Trace (Flow.ObjectEffect.next (execute a w e n op .write) next) h .typeError t :=
  Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp rejected,.done⟩

end JsProof.Test262.ImmutableSpeciesFlow
