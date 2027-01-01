import FlowClassDescriptorDefine
import ObjectCollectDescriptors

/-! Phase one of ObjectDefineProperties. Enumerability and descriptor
    values are looked up in the current heap, using a fixed key list.
    No descriptor is installed by this phase. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DescriptorEffect
open Objects (Heap Key ObjectId Descriptor Found)
open Objects.Properties (Field Fields Hooks Entries)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code next chain)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {hooks : Hooks S} {fire : Dispatcher S Q R}

def mapResult {A B : Type} (f : A → B) (x : Code S Q R A) : Code S Q R B :=
  x.bind fun c => .done (c.map f)

theorem map_iff {A B : Type} {x : Code S Q R A} {ref : ObjectEffect.Operation S A}
    (ok : Implements sys x ref) (f : A → B) :
    Implements sys (mapResult f x) (fun h => (ref h).map (Objects.Outcome.map f)) := by
  have tail : ∀ c : Objects.Completion A,
      Implements sys (.done (c.map f)) (fun h => some (c.map f,h)) :=
    fun _ => Implements.done _
  intro h result t
  rw [mapResult,ok.bind tail,Effect.sequence]
  dsimp only
  cases ref h <;> rfl

def extract (hooks : Hooks S) (fire : Dispatcher S Q R) (fuel src : Nat) (k : Key) :
    Code S Q R (Option Fields) :=
  .read fun h =>
  match h.node src with
  | none => .blocked "missing descriptor source"
  | some obj =>
    match obj.own k with
    | none => .done (.normal none)
    | some d =>
      if d.enumerable then
        next (OrdinaryAccess.read fire (.object src) (some d)) fun v =>
        mapResult some (descriptor hooks fire fuel v)
      else .done (.normal none)

theorem extract_iff (ok : Dispatches sys fire hooks.call) (fuel src k) :
    Implements sys (extract hooks fire fuel src k)
      (fun h => Objects.Properties.extract hooks fuel h src k) := by
  intro h result t
  dsimp only [Objects.Properties.extract]
  rw [extract,Runs.read_iff]
  cases h.node src with
  | none => exact Implements.blocked _
  | some obj =>
    dsimp only
    cases obj.own k with
    | none => exact Implements.done _
    | some d =>
      dsimp only
      cases d.enumerable with
      | false => exact Implements.done _
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,chain (OrdinaryAccess.read_iff ok ..)
          (fun v => map_iff (descriptor_iff ok fuel v) some)]
        dsimp only [Objects.Compound.chain]
        cases Objects.readDescriptor hooks.call h (.object src) (some d) with
        | mk c u => cases c <;> rfl

def collect (hooks : Hooks S) (fire : Dispatcher S Q R) (fuel src : Nat) :
    List Key → Code S Q R Entries
  | [] => .done (.normal [])
  | k :: ks =>
    next (extract hooks fire fuel src k) fun
      | none => collect hooks fire fuel src ks
      | some d => mapResult (fun rest => (k,d) :: rest) (collect hooks fire fuel src ks)

theorem collect_iff (ok : Dispatches sys fire hooks.call) (fuel src keys) :
    Implements sys (collect hooks fire fuel src keys)
      (fun h => Objects.Properties.collect hooks fuel h src keys) := by
  induction keys with
  | nil => exact Implements.done _
  | cons k ks ih =>
    let tails := fun d : Option Fields => match d with
      | none => collect hooks fire fuel src ks
      | some data => mapResult (fun rest => (k,data) :: rest) (collect hooks fire fuel src ks)
    let run := fun (d : Option Fields) (h : Heap S) =>
      let rest := Objects.Properties.collect hooks fuel h src ks
      match d with
      | none => rest
      | some data => rest.map (Objects.Outcome.map fun xs => (k,data) :: xs)
    have follow : ∀ d, Implements sys (tails d) (run d) := by
      intro d
      cases d with
      | none => exact ih
      | some data => exact map_iff ih (fun xs => (k,data) :: xs)
    intro h out t
    change Runs sys (next (extract hooks fire fuel src k) tails) h out t ↔ _
    rw [chain (extract_iff ok fuel src k) follow]
    dsimp only [Objects.Compound.chain,Objects.Properties.collect]
    cases Objects.Properties.extract hooks fuel h src k with
    | none => rfl
    | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

end JsProof.Flow.DescriptorEffect
