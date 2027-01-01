import FlowClassPrivateOrderCursor

/-! Extraction sees the current source object and ordinary property order.
    A loop obtains the iteration value before evaluating its target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open Flow.ObjectEffect (normal normal_iff)

def getAt (src : ObjectId) (k : Key) : Operation V :=
  lift fun h => get inert h src k (.object src) h.nodes.length

def arrayHead (src : ObjectId) : Operation V :=
  normal (getAt src Assign.lengthKey) fun size =>
  (expect size (num 1)).bind fun _ => getAt src (Assign.indexKey 0)

theorem head_iff (src) :
    Implements machine (arrayHead src) (ClassPrivateOrder.arrayHead src) := by
  intro h out t
  rw [arrayHead,normal_iff]
  constructor
  · rintro ⟨_,_,read,more⟩
    obtain ⟨⟨⟩,_,check,last⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := expect_iff.mp check
    exact GeneratorMeta.repack (Runs.action_iff.mp read)
      (GeneratorMeta.repack (by rw [decide_eq_true rfl];rfl) (Runs.action_iff.mp last))
  · intro ok
    obtain ⟨⟨tag,_⟩,read,more⟩ := GeneratorMeta.unpack ok
    cases tag <;> try cases more
    obtain ⟨_,checked,last⟩ := GeneratorMeta.unpack more
    exact ⟨_,_,Runs.action_iff.mpr read,Runs.bind_iff.mpr
      ⟨(),_,expect_iff.mpr ⟨of_decide_eq_true (GeneratorMeta.guarded checked),rfl⟩,
        Runs.action_iff.mpr last⟩⟩

def extract (src : ObjectId) : Pattern → Operation V
  | .element | .iterate => arrayHead src
  | .property => getAt src (key "a")
  | .enumerate =>
    fetch (fun h => h.node src) fun o =>
    match o.ownKeys.filterMap (Enumerate.visible o) with
    | [name] => .done (.normal name)
    | _ => .blocked "expected one enumerable key"

theorem extract_iff (src mode) :
    Implements machine (extract src mode) (Pattern.fetch src mode) := by
  cases mode with
  | element | iterate => exact head_iff _
  | property => exact atomic _
  | enumerate =>
    intro h out t
    rw [extract,fetch_iff,Pattern.fetch]
    constructor
    · rintro ⟨obj,found,rest⟩
      refine GeneratorMeta.repack found ?_
      cases eq : obj.ownKeys.filterMap (Enumerate.visible obj) with
      | nil => rw [eq] at rest; cases rest
      | cons name names =>
        rw [eq] at rest
        cases names <;> cases rest
        rfl
    · intro ok
      obtain ⟨obj,found,done⟩ := GeneratorMeta.unpack ok
      refine ⟨obj,found,?_⟩
      cases eq : obj.ownKeys.filterMap (Enumerate.visible obj) with
      | nil => rw [eq] at done; cases done
      | cons name names =>
        rw [eq] at done
        cases names <;> cases done
        exact .done ..

def perform (loop : Bool) (a : Address) (op : Operation V) : Operation V :=
  if loop then next op fun value => assign (some a) (.done (.normal value))
  else assign (some a) op

theorem perform_iff {loop op f out} (read : Implements machine op f) :
    Runs machine (perform loop a op) h out t ↔ Performed loop a f h (out,t) := by
  rw [← ClassPrivateOrder.perform_iff]
  cases loop with
  | false => exact assign_iff _ read
  | true =>
    exact chain (k := fun v => assign (some a) (.done (.normal v)))
      (g := fun v => ClassPrivateOrder.assign (some a) (fixed v)) read
      (fun v => assign_iff _ (Implements.done (Objects.Completion.normal v)))

end JsProof.Test262.ClassPrivateOrder.OrderFlow
