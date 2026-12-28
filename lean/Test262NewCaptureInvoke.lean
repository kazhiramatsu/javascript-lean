import Test262NewCaptureRead

/-!
The target is read exactly once. Assignments alter the current binding but cannot redirect a captured function. The ordinary constructor looks up NewTarget.prototype, allocates a fresh receiver and writes its field. Both rejected forms preserve their argument effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NewCapture
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object Outcome Completion)
open Objects.CallSequence (Argument Action construct Constructed collect Collected single)
open RelationOrder (Store State bind write read reference key num)
open GeneratorMeta (unpack repack ascii)
open LiteralMethod (Probe)

def build (h : Store) (id : ObjectId) (_ : List V) (target : ObjectId) :
    Option (Outcome State ObjectId) := do
  guard (id == target)
  let some (.field name d) := h.extra.functions.lookup id | none
  let (.normal (.object proto),s) ← read h target (key "prototype") | none
  let (i,t) := s.allocate {prototype := some proto}
  let u ← write t i (key name) (.primitive d)
  pure (.normal i,u)

def enabled (h : Store) (id : ObjectId) : Bool :=
  decide (id ≤ 8) || (h.extra.functions.lookup id).isSome

def ops : Objects.CallSequence.Constructors State := ⟨enabled,build⟩

def readsX (h : Store) := reference h "x"

def assign (name : String) (v : V) : Action State V :=
  fun h => some (.normal v,bind h name v)

def capture (v : V) : List (Argument State) := [single (assign "x" v)]

def savedCall (h : Store) (v : V) := construct ops h readsX (capture v)

theorem postArgument (v : V) (h : Store) :
    Collected h [] (capture v) (.normal [v],bind h "x" v) := .next (vs:=[v]) rfl .done

theorem old (h : Store) {v : V} (initial : RelationOrder.lookup h "x" = some v) :
    readsX h = some (.normal v,h) := by
  unfold readsX reference
  rw [show RelationOrder.root "x" = none from rfl]
  dsimp only
  rw [ite_eq_left (show RelationOrder.localName "x" = true from rfl),initial]

theorem before {h t oldId newValue id} (was : RelationOrder.lookup h "x" = some (.object oldId))
    (made : savedCall h newValue = some (.normal id,t)) :
    RelationOrder.lookup (bind h "x" newValue) "x" = some newValue ∧
    enabled (bind h "x" newValue) oldId = true ∧
    build (bind h "x" newValue) oldId [newValue] oldId = some (.normal id,t) := by
  obtain ⟨_,_,_,_,captured,done,yes,called⟩ := Objects.CallSequence.newTarget
    (Objects.CallSequence.construct_iff.mp made)
  rw [old h was] at captured
  cases captured
  have a := Objects.CallSequence.collect_iff.mpr done
  rw [Objects.CallSequence.collect_iff.mpr (postArgument newValue h)] at a
  cases a
  exact ⟨RelationOrder.binding ..,yes,called⟩

theorem constructed {h id args target obj t} (done : build h id args target = some (.normal obj,t)) :
    id = target ∧ ∃ name d proto s, h.extra.functions.lookup id = some (.field name d) ∧
    Objects.Get RelationOrder.dormant h target (key "prototype") (.object target)
      h.nodes.length (.normal (.object proto),s) ∧ s.node obj = none ∧
    let u := (s.allocate {prototype := some proto}).2
    Objects.Set RelationOrder.dormant u obj (key name) (.primitive d) (.object obj)
      u.nodes.length (.normal true,t) := by
  obtain ⟨_,yes,done⟩ := unpack done
  have same := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded yes)
  split at done
  next name d function =>
    obtain ⟨⟨ans,s⟩,seen,done⟩ := unpack done
    cases ans with
    | normal v =>
      cases v with
      | object proto =>
        obtain ⟨_,put,done⟩ := unpack done
        cases done
        exact ⟨same,name,d,proto,s,function,RelationOrder.read_iff.mp seen,
          s.allocate_fresh {prototype := some proto},RelationOrder.write_iff.mp put⟩
      | _ => cases done
    | _ => cases done
  next => cases done

theorem changedToArray {h : Store} {i : ObjectId} (was : RelationOrder.lookup h "x" = some (.object i))
    (bad : enabled h i = false) :
    savedCall h (.object 2) = some (.typeError,bind h "x" (.object 2)) ∧
    RelationOrder.lookup (bind h "x" (.object 2)) "x" = some (.object 2) ∧
    enabled (bind h "x" (.object 2)) 2 = true :=
  ⟨Objects.CallSequence.rejected (old h was) (postArgument _ h)
    (fun _ eq => by cases eq; exact bad),RelationOrder.binding ..,rfl⟩

def replace (h : Store) : Option (Outcome State V) :=
  let (f,t) := RelationOrder.closure h .empty
  assign "x" (.object f) t

def two (v : V) : List (Argument State) := [single replace,single (assign "argz" v)]

def afterTwo (h : Store) (v : V) :=
  let (f,t) := RelationOrder.closure h .empty
  bind (bind t "x" (.object f)) "argz" v

theorem both (h : Store) (v : V) :
    Collected h [] (two v) (.normal [.object h.nodes.length,v],afterTwo h v) :=
  .next (vs:=[.object h.nodes.length]) rfl (.next (vs:=[v]) rfl .done)

theorem changedToFunction {h : Store} {d} (was : RelationOrder.lookup h "x" = some (.primitive d)) (v : V) :
    construct ops h readsX (two v) = some (.typeError,afterTwo h v) ∧
    RelationOrder.lookup (afterTwo h v) "argz" = some v ∧
    RelationOrder.lookup (afterTwo h v) "x" = some (.object h.nodes.length) ∧
    enabled (afterTwo h v) h.nodes.length = true := by
  refine ⟨Objects.CallSequence.rejected (old h was) (both h v)
      (fun _ eq => by cases eq),RelationOrder.binding ..,?_,?_⟩
  · exact RelationOrder.binding (RelationOrder.closure h .empty).2 "x" (.object h.nodes.length)
  · change (decide (h.nodes.length ≤ 8) ||
      (((h.nodes.length,RelationOrder.Body.empty)::h.extra.functions).lookup h.nodes.length).isSome) = true
    apply (Bool.or_eq_true ..).mpr
    right
    rw [List.lookup.eq_2]
    change (match Nat.beq h.nodes.length h.nodes.length with
      | true => some RelationOrder.Body.empty
      | false => h.extra.functions.lookup h.nodes.length).isSome = true
    rw [Nat.beq_refl]
    rfl

end JsProof.Test262.NewCapture
