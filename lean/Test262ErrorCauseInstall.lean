import ObjectOutcomeTrace
import ObjectProxyHas
import ObjectDescriptor

/-!
ECMA-262 16th edition §20.5.8.1 InstallErrorCause on a fresh extensible receiver. HasProperty and Get are separate, potentially abrupt and stateful. Inherited values count, even when the value is undefined. Out-of-fragment states do not produce JS errors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
abbrev V := Objects.Value
def causeKey := Key.string [99,97,117,115,101]
def hidden (v : V) := Descriptor.data v true false true

variable {S : Type}

def define (i : ObjectId) (k : Key) (v : V) (h : Heap S) : Option (Outcome S Unit) := do
  let o ← h.node i
  guard o.extensible
  guard (o.own k).isNone
  return (.normal (),h.setNode i (o.put k (hidden v)))

def Defined (i : ObjectId) (k : Key) (v : V) (h : Heap S) (out : Outcome S Unit) :=
  ∃ o, h.node i = some o ∧ o.extensible = true ∧ o.own k = none ∧
    out = (.normal (),h.setNode i (o.put k (hidden v)))

theorem define_iff {h : Heap S} :
    define i k v h = some out ↔ Defined i k v h out := by
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
    cases ext : o.extensible <;> rw [ext] at ok
    · cases ok
    cases own : o.own k <;> rw [own] at ok <;> cases ok
    exact ⟨o,node,ext,own,rfl⟩
  · rintro ⟨o,node,ext,clear,rfl⟩
    rw [define,node]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [ext,clear]
    rfl

theorem Defined.result {h t : Heap S} (ok : Defined i k v h (.normal (),t)) :
    ∃ o, t.node i = some o ∧ o.own k = some (hidden v) ∧
      (∀ j, j ≠ i → t.node j = h.node j) ∧ t.extra = h.extra := by
  obtain ⟨o,node,_,_,eq⟩ := ok
  cases eq
  exact ⟨_,Heap.node_setNode node _,Object.own_put _ _ _,
    fun _ ne => Heap.node_setNode_other _ ne _,rfl⟩

structure Access (S : Type) where
  has : Heap S → ObjectId → Key → Option (Outcome S Bool)
  get : Heap S → ObjectId → Key → Option (Outcome S V)

def ordinary (call : Calls S) : Access S where
  has := Proxies.Presence.direct
  get h i k := Objects.get call h i k (.object i) h.nodes.length

def inspect (ops : Access S) (i j : ObjectId) : Bool → Heap S → Option (Outcome S Unit)
  | false,t => some (.normal (),t)
  | true,t => Outcome.after (ops.get t j causeKey) (define i causeKey)

def install (ops : Access S) (h : Heap S) (i : ObjectId) : V → Option (Outcome S Unit)
  | .object j => Outcome.after (ops.has h j causeKey) (inspect ops i j)
  | _ => some (.normal (),h)

def Inspected (ops : Access S) (i j : ObjectId) : Bool → Heap S → Outcome S Unit → Prop
  | false,t,out => out = (.normal (),t)
  | true,t,out => Outcome.Then (ops.get t j causeKey) (Defined i causeKey) out

def Installed (ops : Access S) (h : Heap S) (i : ObjectId) : V → Outcome S Unit → Prop
  | .object j,out => Outcome.Then (ops.has h j causeKey) (Inspected ops i j) out
  | _,out => out = (.normal (),h)

theorem install_iff {h : Heap S} {ops : Access S} :
    install ops h i options = some out ↔ Installed ops h i options out := by
  have unchanged {t : Heap S} : some (Objects.Completion.normal (),t) = some out ↔
      out = (.normal (),t) := ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩
  cases options with
  | primitive | symbol => exact unchanged
  | object j =>
    refine Outcome.then_iff (next:=Inspected ops i j) ?_
    intro b t
    cases b with
    | false => exact unchanged
    | true => exact Outcome.then_iff (next:=Defined i causeKey) (fun _ _ => define_iff)

theorem has_abrupt {h t : Heap S} {ops : Access S}
    (failed : ops.has h j causeKey = some (.throwValue e,t)) (i : ObjectId) :
    install ops h i (.object j) = some (.throwValue e,t) :=
  Outcome.abort failed _

theorem no_get {h t : Heap S} {ops : Access S}
    (missing : ops.has h j causeKey = some (.normal false,t)) (i : ObjectId) :
    install ops h i (.object j) = some (.normal (),t) := by
  rw [install,missing];rfl

theorem get_abrupt {h t u : Heap S} {ops : Access S}
    (present : ops.has h j causeKey = some (.normal true,t))
    (failed : ops.get t j causeKey = some (.throwValue e,u)) (i : ObjectId) :
    install ops h i (.object j) = some (.throwValue e,u) := by
  rw [install,present]
  exact Outcome.abort failed _

theorem present {h t u : Heap S} {ops : Access S}
    (exists_ : ops.has h j causeKey = some (.normal true,t))
    (read : ops.get t j causeKey = some (.normal v,u))
    (node : u.node i = some o) (ext : o.extensible = true) (fresh : o.own causeKey = none) :
    install ops h i (.object j) = some (.normal (),u.setNode i (o.put causeKey (hidden v))) :=
  install_iff.mpr (Outcome.Follows.normal exists_ (Outcome.Follows.normal read ⟨o,node,ext,fresh,rfl⟩))

end JsProof.Test262.ErrorCause
