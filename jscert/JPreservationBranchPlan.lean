import JPreservationBoolean

/-!
Predictions for GetValue followed by ToBoolean. Requiring a unique
preimage for the raw GetValue slot excludes raw integers that could
otherwise have been coerced by the completion constructor.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

inductive Stage where
  | asBoolean | query | convert | emit

def Stage.code : Stage → String
  | .asBoolean => "spec_to_boolean"
  | .query => "spec_expr_get_value_conv"
  | .convert => "spec_expr_get_value_conv_1"
  | .emit => "spec_expr_get_value_conv_2"

private def decode : String → Option Stage
  | "spec_to_boolean" => some .asBoolean
  | "spec_expr_get_value_conv" => some .query
  | "spec_expr_get_value_conv_1" => some .convert
  | "spec_expr_get_value_conv_2" => some .emit
  | _ => none

private theorem decoded (j : Stage) : decode j.code = some j := by cases j <;> rfl

theorem Stage.inj {i j : Stage} (eq : i.code = j.code) : i = j := by
  have h := congrArg decode eq
  rw [decoded,decoded] at h
  exact Option.some.inj h

theorem Stage.watched (j : Stage) : watch j.code = true := by cases j <;> rfl

inductive Plan (s c : T) : Stage → List T → T → Prop where
  | base {v} : Value s v → Plan s c .asBoolean [v] (normalOut s (flag (truth v)))
  | atom {e v} : Atom c e v → UniqueRaw v →
      Plan s c .query [conversion,e] (answer s (flag (truth v)))
  | got {v} : Value s v → Plan s c .convert [conversion,answer s v] (answer s (flag (truth v)))
  | finish (b : Bool) : Plan s c .emit [normalOut s (flag b)] (answer s (flag b))

def Check (s c e o : T) : Prop :=
  ∀ {i xs expected}, StateOK s → Context s c → Plan s c i xs expected →
    e = .node i.code xs → o = expected

def Checked : Judgment → Prop
  | .expr st cx p out => Check st.val cx.val p.val out.val
  | .spec st cx p out => Check st.val cx.val p.val out.val
  | _ => True

variable {s c e o v : T}

theorem onStage (i : Stage) (xs : List T)
    (route : Total.route i.code xs.length = some (i.code,xs.length,"node"))
    (step : ∀ {ys expected}, StateOK s → Context s c → Plan s c i ys expected →
      xs = ys → o = expected) : Check s c (op {} i.code xs) o := by
  intro j ys expected hs hc plan code
  obtain ⟨tag,args⟩ := unwrap route code
  cases Stage.inj tag
  exact step hs hc plan args

theorem outside {tag : String} {xs : List T}
    (r : route tag xs.length = some (tag,xs.length,"node")) (skip : decode tag = none) :
    Check s c (op {} tag xs) o := by
  intro i _ _ _ _ _ code
  rw [(unwrap r code).1,decoded] at skip
  contradiction

theorem quiet {i xs expected} (h : Plan s c i xs expected) :
    outAt (.node i.code xs) = absent ∨
    ∃ t w, outAt (.node i.code xs) = present (normalOut t w) := by
  cases h with
  | finish b => exact .inr ⟨s,flag b,rfl⟩
  | _ => exact .inl rfl

theorem aborted {k : String}
    (r : route k 1 = some (k,1,"compute"))
    (run : compute {} k [e] = some (outAt e))
    (guard : op {} k [e] = op {} "Some" [v])
    (test : op {} "abort" [v] = yes) : Check s c e o := by
  intro j xs post _ _ pred code
  have vok := single_arg (k := "abort") (v := v) (by rw [test]; exact Primitive.clean (.boolean true))
  rw [node_eq r70 (single_ok vok)] at guard
  rw [compute_eq r (node_inputs guard) run,code] at guard
  rcases quiet pred with empty | ⟨t,w,normal⟩
  · rw [empty] at guard
    exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj guard).1)
  · rw [normal] at guard
    have eq := singleton (T.node.inj guard).2
    subst v
    have normal_ok : op {} "abort" [normalOut t w] = no :=
      compute_eq r74 (single_ok vok) rfl
    rw [normal_ok] at test
    cases test

end JsProof.JSCert.Typed.Invariant.Branch
