import FlowConstructionEntry
import FlowUpdates

/-! Characterize the evaluation order and every abrupt completion,
including effects left by argument or prototype accessors. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
variable {m : Module} {s t u v : World} {sys : Machine} {out : Reply}

theorem Runs.force_value_iff {p : Action Val} :
    Runs sys (force m (JsProof.Flow.rvalue p)) s out t ↔ Runs sys p s out t := by
  rw [force,JsProof.Flow.rvalue,Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨tag,w,first,rest⟩
    rw [Act.bind,Runs.bind_iff] at first
    obtain ⟨a,q,ran,wrap⟩ := first
    cases a <;> obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp wrap <;>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest <;> exact ran
  · intro ran
    cases out with
    | ok x => exact ⟨_,_,ran.rvalue,.done⟩
    | error e => exact ⟨_,_,ran.aborted,.done⟩

theorem Runs.force_bind_iff {A : Type} {p : Action A} {k : A → Action Val} :
    Runs sys (force m (Act.bind p (fun x => JsProof.Flow.rvalue (k x)))) s out t ↔
      Runs sys (Act.bind p k) s out t := by
  rw [force,Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨tag,w,first,rest⟩
    rw [Act.bind,Runs.bind_iff] at first
    obtain ⟨a,q,ran,wrap⟩ := first
    cases a with
    | error e =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp wrap
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
      exact ran.aborted
    | ok x =>
      apply ran.thenDo
      exact (Runs.force_value_iff (m := m)).mp
        (Runs.bind_iff.mpr ⟨tag,w,wrap,rest⟩)
  · intro ok
    rw [Act.bind,Runs.bind_iff] at ok
    obtain ⟨a,q,ran,tail⟩ := ok
    cases a with
    | error e =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail
      exact ⟨_,_,ran.aborted,.done⟩
    | ok x =>
      obtain ⟨tag,w,wrap,rest⟩ := Runs.bind_iff.mp
        ((Runs.force_value_iff (m := m) (p := k x)).mpr tail)
      exact ⟨_,_,ran.thenDo wrap,rest⟩

namespace Construction
variable {i nt fresh j : Nat} {r : Route} {args : List Val} {proto target : Val}

def parent : Val → Nat
  | .object i => i
  | _ => 0

/-- A function used as a prototype is outside this realm. Missing heap
entries cannot supply a receiver or turn into a JavaScript exception. -/
def Ready (m : Module) (s : World) (p : Nat) :=
  Proxy.exotic s.heap p = false ∧ (Module.callableIn m s.heap p).isSome = false ∧ (s.heap.node p).isSome = true

theorem allocate_iff {o : Exit Nat} :
    Runs sys (allocate m proto) s o t ↔ Ready m s (parent proto) ∧
      o = .ok s.heap.nodes.length ∧ t = freshWorld s (parent proto) := by
  rw [allocate.eq_def,Runs.read_iff]
  change Runs sys (if Proxy.exotic s.heap (parent proto) then .blocked "proxy as prototype"
    else if (Module.callableIn m s.heap (parent proto)).isSome then
    .blocked "prototype is a function" else if (s.heap.node (parent proto)).isSome then
    .write (freshWorld s (parent proto)) (Act.pure s.heap.nodes.length)
    else .blocked "missing construction prototype") s o t ↔ _
  unfold Ready
  cases px : Proxy.exotic s.heap (parent proto)
  case true =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨bad,_⟩,_⟩; cases bad
  simp only [Bool.false_eq_true,↓reduceIte,true_and]
  cases fn : (Module.callableIn m s.heap (parent proto)).isSome with
  | true =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨bad,_⟩,_⟩; cases bad
  | false =>
    cases seen : (s.heap.node (parent proto)).isSome with
    | false =>
      constructor
      · intro bad; cases bad
      · rintro ⟨⟨_,bad⟩,_⟩; cases bad
    | true =>
      constructor
      · intro ran
        obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp ran)
        exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
      · rintro ⟨_,rfl,rfl⟩
        exact .write .done

def BuiltBase (sys : Machine) (m : Module) (r : Route) (args : List Val)
    (s : World) (out : Reply) (t : World) : Prop :=
  Follows sys s (Act.readAt m r.newTarget (key "prototype"))
    (fun proto u res endState =>
      Ready m u (parent proto) ∧
      ∃ o, Runs sys (.send (.enterNew r.body u.heap.nodes.length r.newTarget
        (r.prefixArgs ++ args))) (freshWorld u (parent proto)) o endState ∧
          res = finish u.heap.nodes.length o) out t

theorem buildBase_iff : Runs sys (buildBase m r args) s out t ↔ BuiltBase sys m r args s out t := by
  unfold buildBase BuiltBase
  apply Runs.then_iff
  intro p w res z
  rw [Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨a,q,alloc,ran⟩
    obtain ⟨ready,rfl,rfl⟩ := allocate_iff.mp alloc
    exact ⟨ready,call_iff.mp ran⟩
  · rintro ⟨ready,ran⟩
    exact ⟨_,_,allocate_iff.mpr ⟨ready,rfl,rfl⟩,call_iff.mpr ran⟩

def Built (sys : Machine) (m : Module) (r : Route) (args : List Val)
    (s : World) (out : Reply) (t : World) : Prop :=
  if r.derived then Runs sys (.send (.derived r.body r.newTarget (r.prefixArgs ++ args))) s out t
  else BuiltBase sys m r args s out t

theorem build_iff : Runs sys (build m r args) s out t ↔ Built sys m r args s out t := by
  rw [build,Built]
  cases r.derived with
  | false => exact buildBase_iff
  | true => exact Iff.rfl

theorem direct_iff :
    Runs sys (direct m (.object i) args) s out t ↔
      Follows sys s (checked m i i) (fun route => Built sys m route args) out t := by
  rw [direct]
  exact Runs.then_iff fun _ _ _ _ => build_iff

theorem construction_iff {e : Expr} {es : List Expr} :
    Runs sys (eval m (.construct e es)) s out t ↔
      Follows sys s (eval m e) (fun target u =>
        Follows sys u (arguments m es) (fun vs w a z => Runs sys (direct m target vs) w a z))
        out t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact Runs.then_iff fun _ _ _ _ => Runs.then_iff fun _ _ _ _ => Iff.rfl

theorem collect_iff :
    Runs sys (collect m r (.object j)) s out t ↔
      Follows sys s (Forward.provide (Forward.reads m) none j) (Built sys m r) out t := by
  rw [collect]
  exact Runs.then_iff fun _ _ _ _ => build_iff

theorem reflect_iff {rest : List Val} :
    Runs sys (reflect m (.object i :: .object j :: .object nt :: rest)) s out t ↔
      Follows sys s (checked m i nt) (fun route x =>
        Follows sys x (checked m nt nt) (fun _ y =>
          Follows sys y (Forward.provide (Forward.reads m) none j) (Built sys m route))) out t := by
  rw [reflect]
  exact Runs.then_iff fun _ _ _ _ => Runs.then_iff fun _ _ _ _ => collect_iff

end Construction
end JsProof.Flow
