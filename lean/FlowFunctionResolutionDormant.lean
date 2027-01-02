import FlowFunctionResolutionCase

/-!
Dormant declarations install body tags without calling them. Allocation,
globals and callable identity are sufficient for the typeof observations.
A nested declaration in an unexecuted body remains out of scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionResolutionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter bodyAt)
open FunctionNew (Form base)
open FunctionResolution (Mode string)
open VariableGlobal (Reference value global)
open VariableHoist (populate)
variable {A B S : Type} {g t : Object} {h u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionResolution.Program}

open FunctionResolution.Dormant (Store Body entries typeOf setupAll)
open FunctionNewComposition (ordinary ordinary_eq)
abbrev Registry := Heap Store

def register (name : String) (body : Body) : Code Registry Unit :=
  (ordinary name 0).bind fun i => .read fun h =>
    let g := h.extra.globals.put (key name) (.data (.object i) true true false)
    .write {h with extra := ⟨g,(i,body)::h.extra.registry⟩} (.done ())

theorem register_eq (name body h) :
    store (register name body) h = some (FunctionResolution.Dormant.register h name body) := rfl

def registerAll : List (String × Body) → Code Registry Unit
  | [] => .done ()
  | (name,b)::rest => (register name b).bind fun _ => registerAll rest

theorem registerAll_eq (entries h) : store (registerAll entries) h =
    some (FunctionResolution.Dormant.install h entries) := by
  induction entries generalizing h with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨name,b⟩ := pair
    rw [registerAll,store_then,register_eq,some_bind,FunctionResolution.Dormant.install]
    exact ih _

def kind (name : String) : Code Registry V := .read fun h =>
  match h.extra.globals.own (key name) with
  | none => .done (str "undefined")
  | some (.data (.object i) ..) =>
    insist (h.extra.registry.any fun entry => entry.1 == i) (.done (str "function"))
  | _ => .blocked "expected a registered function"

theorem kind_eq (name h) : effect (kind name) h = (typeOf h name).map (fun v => (v,h)) := by
  rw [kind,effect,typeOf]
  cases h.extra.globals.own (key name) with
  | none => rfl
  | some d =>
    cases d with
    | data v _ _ _ =>
      cases v with
      | object i => dsimp only; cases h.extra.registry.any (fun entry => entry.1 == i) <;> rfl
      | _ => rfl
    | _ => rfl

def types : List String → Code Registry (List V)
  | [] => .done []
  | x::xs => (kind x).bind fun v => (types xs).bind fun vs => .done (v::vs)

def kinds (h : Registry) : List String → Option (List V)
  | [] => some []
  | x::xs => do pure ((← typeOf h x)::(← kinds h xs))

theorem types_eq (names h) : effect (types names) h =
    (kinds h names).map (fun vs => (vs,h)) := by
  induction names with
  | nil => rfl
  | cons name rest ih =>
    rw [types,accessing (kind_eq ..),kinds]
    cases typeOf h name with
    | none => rfl
    | some v =>
      rw [some_bind,accessing ih]
      cases kinds h rest <;> rfl

def names := ["__func","__func__2","__func__3","__func__4","__func__5","__func__6"]

def allDormant (s : Text) := (registerAll (entries s)).bind fun _ => types names

theorem readings_eq (h : Registry) : kinds h names = (do
    pure [← typeOf h "__func",← typeOf h "__func__2",← typeOf h "__func__3",
      ← typeOf h "__func__4",← typeOf h "__func__5",← typeOf h "__func__6"]) := by
  unfold names
  rw [kinds]
  cases typeOf h "__func" with
  | none => rfl
  | some a =>
    rw [kinds]
    cases typeOf h "__func__2" with
    | none => rfl
    | some b =>
      rw [kinds]
      cases typeOf h "__func__3" with
      | none => rfl
      | some c =>
        rw [kinds]
        cases typeOf h "__func__4" with
        | none => rfl
        | some d =>
          rw [kinds]
          cases typeOf h "__func__5" with
          | none => rfl
          | some e =>
            rw [kinds]
            cases typeOf h "__func__6" <;> rfl

theorem dormant_eq (s) :
    view (allDormant s) (base {}) = FunctionResolution.Dormant.run s := by
  rw [allDormant,next,registerAll_eq,some_bind,seeing (types_eq ..),readings_eq];rfl

theorem dormant_result (s) :
    Trace (allDormant s) (base {}) (List.replicate 6 (str "function")) (setupAll s) ∧
      (setupAll s).nodes.length = 16 ∧
      (setupAll s).extra.globals.own (key "B") = none ∧
      (setupAll s).extra.globals.own (key "inc") = none := by
  obtain ⟨ok,len,b,inc,_⟩ := FunctionResolution.Dormant.uncalled s
  refine ⟨?_,len,b,inc⟩
  rw [Trace,trace_iff,allDormant,resume,registerAll_eq,some_bind,types_eq]
  have eq := (dormant_eq s).trans ok
  rw [allDormant,next,registerAll_eq,some_bind,seeing (types_eq ..)] at eq
  rw [eq];rfl

def hiddenNested := (register "__func" .inner).bind fun _ => types ["__func","__gunc"]

theorem hiddenNested_eq : view hiddenNested (base {}) = FunctionResolution.Dormant.nested := by
  rw [hiddenNested,next,register_eq,some_bind,seeing (types_eq ..)];rfl

end JsProof.Test262.FunctionResolutionComposition
