import Test262Frame

/-! Observable frame invariants independent of any fixture. The assumed
global binding belongs to the incoming Script realm. The fresh argument
record therefore cannot alias it. Boxing never replaces a preexisting
object. A primitive payload is preserved when the frame is installed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FrameScripts
open Objects Values ArrayCallback

variable {h t : Realm} {strict : Bool} {call : Invocation} {e : Entry}
  {v : V} {o : Object} {i : ObjectId}

theorem incoming_global : initial.node global = some SearchScripts.plain := rfl

theorem binding_preserves {x y : V} (bound : BindsThis box global h strict x y t)
    (live : h.node i = some o) : t.node i = some o := by
  cases bound with
  | exactValue | reference | null | undef => exact live
  | wrapper _ boxed =>
    obtain ⟨_,_,_,_,_,_,_,kept⟩ := Assign.freshBox_effect boxed
    exact kept _ _ live

theorem Enters.preserves (ok : Enters strict h call e t) (live : h.node i = some o) :
    t.node i = some o := by
  cases ok with
  | @mk receiver mid j next bound eq =>
    have kept : (arguments mid call.args).2.node i = some o :=
      Heap.allocate_preserves (binding_preserves bound live)
        (argumentRecord ArrayScripts.objectProto call.args)
    rw [eq] at kept
    exact kept

theorem Enters.fresh (ok : Enters strict h call e t) :
    h.node e.arguments = none := by
  obtain ⟨_,_,mid,bound,fresh,_⟩ := ok.recorded
  cases live : h.node e.arguments with
  | none => rfl
  | some obj => rw [binding_preserves bound live] at fresh; cases fresh

theorem Enters.distinct (ok : Enters strict h call e t) (live : h.node global = some o) :
    e.arguments ≠ global := by
  intro eq
  have fresh := ok.fresh
  rw [eq,live] at fresh
  cases fresh

theorem Enters.separate {another : Invocation} {other : Entry} {next : Realm}
    (ok : Enters strict h call e t) (second : Enters strict t another other next) :
    other.arguments ≠ e.arguments := by
  intro eq
  have fresh := second.fresh
  rw [eq,ok.recorded.2.1] at fresh
  cases fresh

theorem guard_local (different : i ≠ global) :
    (guard ((i != global) = true) : Option Unit) = some () := by
  have ne : (i == global) = false := by
    cases same : i == global with
    | false => rfl
    | true => exact False.elim (different (Nat.eq_of_beq_eq_true same))
  have ok : (i != global) = true := by
    change (!(i == global)) = true
    rw [ne]; rfl
  unfold guard
  rw [ite_eq_left ok]
  rfl

theorem found_own {k : Key} {d : Descriptor} (hit : h.node i = some o) (own : o.own k = some d) :
    search h i k h.nodes.length = some (some ⟨i,d⟩) := by
  cases n : h.nodes.length with
  | zero =>
    have smaller := Heap.node_lt hit
    rw [n] at smaller
    exact False.elim (Nat.not_lt_zero _ smaller)
  | succ fuel =>
    rw [search,hit]
    dsimp only
    rw [own]

theorem read_own {k : Key} {w a b : Bool} (different : i ≠ global) (hit : h.node i = some o)
    (own : o.own k = some (.data v w a b)) : read h i k = some v :=
  Assign.bind_some_iff.mpr ⟨(),guard_local different,Assign.bind_some_iff.mpr ⟨_,found_own hit own,rfl⟩⟩

theorem Enters.length (ok : Enters strict h call e t) (live : h.node global = some o) :
    read t e.arguments Assign.lengthKey = some (indexValue call.args.length) :=
  read_own (ok.distinct live) ok.recorded.2.1 (argument_length _ _)

theorem Enters.argument (ok : Enters strict h call e t) (live : h.node global = some o)
    (small : call.args.length ≤ Arrays.maxLength) {k : Nat} (bounded : k < Arrays.maxLength)
    (present : (call.args.drop k).head? = some v) (params : List String) :
    Subject.eval ⟨params,e⟩ t (.arg k) = some v := by
  have index := argument_index ArrayScripts.objectProto small bounded
  rw [present] at index
  exact read_own (ok.distinct live) ok.recorded.2.1 index

theorem Enters.valueOf (ok : Enters strict h call e t) {d : Datum}
    (actual : call.thisArg = .primitive d) (supported : payload d = true) :
    FrameScripts.valueOf t e.receiver = some (.primitive d) := by
  cases ok with
  | @mk receiver mid j next bound eq =>
    rw [actual] at bound
    have same : FrameScripts.valueOf (arguments mid call.args).2 receiver =
        FrameScripts.valueOf mid receiver := rfl
    rw [eq] at same
    exact same.trans (bound_valueOf bound supported)

theorem Enters.mode (ok : Enters strict h call e t) :
    (strict = true → e.receiver = call.thisArg) ∧
    (strict = false → (call.thisArg = .undef ∨ call.thisArg = .primitive .null) →
      e.receiver = .object global) ∧
    (∀ id, call.thisArg = .object id → e.receiver = .object id) := by
  obtain ⟨_,_,mid,bound,_,_⟩ := ok.recorded
  have run := bindThis_iff.mpr bound
  refine ⟨?_,?_,?_⟩
  · intro yes
    rw [yes,strict_this] at run
    exact (congrArg Prod.fst (Option.some.inj run)).symm
  · intro no nullish
    rcases nullish with empty|null
    · rw [no,empty] at run
      exact (congrArg Prod.fst (Option.some.inj run)).symm
    · rw [no,null] at run
      exact (congrArg Prod.fst (Option.some.inj run)).symm
  · intro id ref
    rw [ref,object_this] at run
    exact (congrArg Prod.fst (Option.some.inj run)).symm

private theorem term_preserves {before after : SearchScripts.Realm} {a : SearchScripts.Term}
    (live : before.node i = some o) (done : a.eval before = some (v,after)) :
    after.node i = some o := by
  cases a with
  | scalar | name =>
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp done
    cases eq; exact live
  | builtin => cases done; exact live
  | box =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp done
    obtain ⟨⟨result,t⟩,boxed,eq⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal =>
      cases eq
      obtain ⟨_,_,_,_,_,_,_,kept⟩ := Assign.freshBox_effect boxed
      exact kept _ _ live
    | _ => cases eq
  | symbol =>
    cases done
    exact Heap.allocate_preserves live {}
  | emptyObject =>
    cases done
    exact Heap.allocate_preserves live SearchScripts.plain
  | emptyArray =>
    cases done
    exact Heap.allocate_preserves live (Arrays.build (some ArrayScripts.arrayProto) 0 [])

theorem Allocation.node {kind : Allocation} (ok : kind.eval h = some (v,t))
    (live : h.node i = some o) : t.node i = some o := by
  cases kind with
  | branded b =>
    cases ok
    exact Heap.allocate_preserves live {prototype := some b.prototype}
  | routine n =>
    cases ok
    exact Heap.allocate_preserves live (CallbackScripts.routine n)
  | plain term =>
    obtain ⟨⟨v',final⟩,done,eq⟩ := Assign.map_some ok
    cases eq
    exact term_preserves (before := project h) live done
  | child =>
    obtain ⟨parent,_,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq; exact Heap.allocate_preserves live {prototype := some parent}

theorem ResultExpr.node {f : Frame} {result : ResultExpr}
    (evaluated : result.eval f h = some (v,t)) (live : h.node i = some o) : t.node i = some o := by
  cases result with
  | empty => cases evaluated; exact live
  | value =>
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp evaluated
    cases eq; exact live
  | fresh => exact Allocation.node evaluated live

private theorem update_node {f : Frame} {id : String} (ok : update f h id v = some t)
    (live : h.node i = some o) : t.node i = some o := by
  obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq; exact live

theorem Runs.node {f : Frame} {flow : Flow} {code : Body} (ran : Runs f h code flow t)
    (live : h.node i = some o) : t.node i = some o := by
  induction ran with
  | skip => exact live
  | assign _ stored => exact update_node stored live
  | increment stored =>
    obtain ⟨v,_,rest⟩ := Assign.bind_some_iff.mp stored
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp rest
        exact update_node ok live
      | _ => cases rest
    | _ => cases rest
  | finish evaluated => exact ResultExpr.node evaluated live
  | yes _ _ _ ih | no _ _ _ ih | exit _ ih => exact ih live
  | next _ _ first second => exact second (first live)

theorem Applied.preserves {body : Callback} {result : Outcome State V}
    (done : Applied strict body h call result) (live : h.node i = some o) :
    result.2.node i = some o := by
  cases done with
  | normal began ran => exact ran.node (began.preserves live)

theorem Applied.retained {body : Callback} {result : Outcome State V}
    (done : Applied strict body h call result) :
    ∃ e : Entry, h.node e.arguments = none ∧
      result.2.node e.arguments = some (argumentRecord ArrayScripts.objectProto call.args) ∧
      result.2.extra.entered = e :: h.extra.entered := by
  cases done with
  | normal began ran =>
    have log := ran.preserved.trans began.logged
    exact ⟨_,began.fresh,ran.node began.recorded.2.1,congrArg Prod.fst log⟩

end JsProof.Test262.FrameScripts
