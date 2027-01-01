import JPreservationBindOps

/-!
A specification of the environment-binding subroutine for a fresh
catch cell. Both the initial state and the intermediate states are
determined before any derivation is supplied.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


structure Ready (s c k v : T) (n : Nat) : Prop where
  state : StateOK s
  context : Context s c
  alloc : Allocation s n
  key : Name k
  value : Value s v

variable {s c k v t e o a : T} {n : Nat}

theorem Ready.open_state (h : Ready s c k v n) : StateOK (opened s n) :=
  opened_ok h.state h.alloc

theorem Ready.init_state (h : Ready s c k v n) : StateOK (written s n k Concrete.undef) :=
  written_ok h.state h.alloc h.key (.primitive .undef)

theorem Ready.finish (h : Ready s c k v n) : StateOK (written s n k v) :=
  written_ok h.state h.alloc h.key h.value

theorem Ready.init_ctx (h : Ready s c k v n) : Context (written s n k Concrete.undef) c :=
  h.context.later ((written_frame h.alloc k _).later h.state)

theorem Ready.catch_ctx (h : Ready s c k v n) : Context (written s n k v) (caughtCtx c n) :=
  scoped_ok h.state h.context h.alloc _ _

theorem Ready.created_clean (h : Ready s c k v n) :
    (normalOut (written s n k Concrete.undef) emptyRV).ok = true :=
  Outcome.clean (.terminated h.init_state (.normal .empty))

theorem Ready.output_clean (h : Ready s c k v n) :
    (normalOut (written s n k v) emptyRV).ok = true :=
  Outcome.clean (.terminated h.finish (.normal .empty))

inductive Stage where
  | create | declare | start | created | store | assign

def Stage.code : Stage → String
  | .create => "spec_env_record_create_mutable_binding"
  | .declare => "spec_env_record_create_mutable_binding_1"
  | .start => "spec_env_record_create_set_mutable_binding"
  | .created => "spec_env_record_create_set_mutable_binding_1"
  | .store => "spec_env_record_set_mutable_binding"
  | .assign => "spec_env_record_set_mutable_binding_1"

private def decode : String → Option Stage
  | "spec_env_record_create_mutable_binding" => some .create
  | "spec_env_record_create_mutable_binding_1" => some .declare
  | "spec_env_record_create_set_mutable_binding" => some .start
  | "spec_env_record_create_set_mutable_binding_1" => some .created
  | "spec_env_record_set_mutable_binding" => some .store
  | "spec_env_record_set_mutable_binding_1" => some .assign
  | _ => none

private theorem decoded (j : Stage) : decode j.code = some j := by cases j <;> rfl

theorem Stage.inj {i j : Stage} (eq : i.code = j.code) : i = j := by
  have h := congrArg decode eq
  rw [decoded,decoded] at h
  exact Option.some.inj h

theorem Stage.watched (j : Stage) : watch j.code = true := by cases j <;> rfl

inductive Plan (s k v : T) (n : Nat) : Stage → T → List T → T → Prop where
  | start : Plan s k v n .start (opened s n) [index n,k,absent,v,no] (written s n k v)
  | create : Plan s k v n .create (opened s n) [index n,k,absent] (written s n k Concrete.undef)
  | declare : Plan s k v n .declare (opened s n) [index n,k,no,envDecl nilV]
      (written s n k Concrete.undef)
  | created : Plan s k v n .created (opened s n)
      [normalOut (written s n k Concrete.undef) emptyRV,index n,k,v,no] (written s n k v)
  | store : Plan s k v n .store (written s n k Concrete.undef) [index n,k,v,no] (written s n k v)
  | assign : Plan s k v n .assign (written s n k Concrete.undef)
      [index n,k,v,no,envDecl (cell k Concrete.undef)] (written s n k v)

def Check (a c e o : T) : Prop :=
  ∀ {s k v n i xs t}, Ready s c k v n → Plan s k v n i a xs t →
    e = .node i.code xs → o = normalOut t emptyRV

def Checked : Judgment → Prop
  | .expr st cx p out => Check st.val cx.val p.val out.val
  | _ => True

theorem onStage (i : Stage) (xs : List T)
    (route : Total.route i.code xs.length = some (i.code,xs.length,"node"))
    (step : ∀ {s k v n ys t}, Ready s c k v n → Plan s k v n i a ys t →
      xs = ys → o = normalOut t emptyRV) : Check a c (op {} i.code xs) o := by
  intro s k v n j ys t ready plan code
  obtain ⟨tag,args⟩ := unwrap route code
  cases Stage.inj tag
  exact step ready plan args

theorem outside {tag : String} {xs : List T}
    (r : route tag xs.length = some (tag,xs.length,"node")) (skip : decode tag = none) :
    Check a c (op {} tag xs) o := by
  intro _ _ _ _ i xs _ _ _ code
  rw [(unwrap r code).1,decoded] at skip
  contradiction

theorem not_abrupt {x} (guard : op {} "out_of_ext_expr" [e] = op {} "Some" [x])
    (test : op {} "abort" [x] = yes) : Check a c e o := by
  intro s k v n i xs t _ plan code
  have ok := single_arg (k := "abort") (v := x) (by rw [test]; exact Primitive.clean (.boolean true))
  rw [node_eq r70 (single_ok ok)] at guard
  rw [compute_eq (v := outAt e) r375 (node_inputs guard) rfl,code] at guard
  have quiet : outAt (.node i.code xs) = absent ∨
      outAt (.node i.code xs) = present (normalOut (written s n k Concrete.undef) emptyRV) := by
    cases plan with
    | created => exact .inr rfl
    | _ => exact .inl rfl
  rcases quiet with quiet | quiet
  · rw [quiet] at guard
    exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj guard).1)
  · rw [quiet] at guard
    have eq := singleton (T.node.inj guard).2
    subst x
    rw [compute_eq (v := no) r74 (single_ok ok) rfl] at test
    cases test

end JsProof.JSCert.Typed.Invariant.Catch
