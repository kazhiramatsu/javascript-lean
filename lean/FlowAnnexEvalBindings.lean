import FlowAnnexEvalPublication
import Test262AnnexEvalBindings

/-!
ES2025 Annex B.3.2.3. Compute the alias names from every arm, before
any command chooses a branch. An explicit function uses the projected
ordinary declaration rules. An existing ordinary name prevents a second
alias declaration. The explicit variable case preserves the old value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


open AnnexEval (Ordinary ordinary legacy need)

variable {decl : Ordinary}

def aliases (decl : Ordinary) (home : Home) (flag : Bool) : List Name → Plan Unit
  | [] => .done ()
  | x::xs =>
    let one := if need decl x then ensure home flag x else (.done () : Plan Unit)
    one.bind fun _ => aliases decl home flag xs

theorem aliases_eq (decl : Ordinary) (home : Home) (flag : Bool) (names : List Name) (s : State) :
    store (aliases decl home flag names) s = AnnexEval.bindings decl home flag names s := by
  induction names generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [aliases,store_then,AnnexEval.bindings]
    have first :
        store (if need decl x then ensure home flag x else (.done () : Plan Unit)) s =
        (if need decl x then AnnexEval.ensure home flag x s else some s) := by
      split
      · exact ensure_eq ..
      · rfl
    rw [first]
    exact continue_eq ih

theorem aliases_iff :
    Trace (aliases decl home flag names) s () t ↔ AnnexEval.Aliases decl home flag names s t := by
  rw [Trace,store_trace,aliases_eq,AnnexEval.bindings_iff]

theorem aliases_append {left right : List Name} :
    Trace (aliases decl home flag (left ++ right)) s () t ↔
    ∃ mid, Trace (aliases decl home flag left) s () mid ∧
      Trace (aliases decl home flag right) mid () t := by
  induction left generalizing s with
  | nil =>
    constructor
    · exact fun ran => ⟨_,.refl,ran⟩
    · rintro ⟨_,a,b⟩;cases (done_iff.mp a).2;exact b
  | cons x xs ih =>
    rw [List.cons_append,aliases,then_iff]
    constructor
    · rintro ⟨mid,a,b⟩
      obtain ⟨u,first,last⟩ := ih.mp b
      exact ⟨_,then_iff.mpr ⟨_,a,first⟩,last⟩
    · rintro ⟨u,a,b⟩
      rw [aliases,then_iff] at a
      obtain ⟨mid,first,last⟩ := a
      exact ⟨_,first,ih.mpr ⟨u,last,b⟩⟩

def explicit (home : Home) (flag : Bool) : Ordinary → Plan Unit
  | .absent => .done ()
  | .variableName => ensure home flag .f
  | .function b => .read fun s => insist (AnnexEval.get s home .f).isNone <|
      (ensure home flag .f).bind fun _ => publish home b

theorem explicit_eq (home : Home) (flag : Bool) (s : State) (decl : Ordinary) :
    store (explicit home flag decl) s = AnnexEval.explicitBinding home flag s decl := by
  cases decl with
  | absent => rfl
  | variableName => exact ensure_eq ..
  | function b =>
    rw [explicit,store_read,store_test,AnnexEval.explicitBinding]
    apply continue_eq
    intro _
    exact store_after (ensure_eq ..) (publish_eq home b)

def instantiate (home : Home) (flag : Bool) (cs : AnnexEval.Code) : Plan Unit :=
  (aliases (ordinary cs) home flag (legacy cs)).bind fun _ => explicit home flag (ordinary cs)

theorem instantiate_eq (home : Home) (flag : Bool) (cs : AnnexEval.Code) (s : State) :
    store (instantiate home flag cs) s = AnnexEval.instantiate home flag cs s :=
  store_after (aliases_eq ..) (fun mid => explicit_eq home flag mid (ordinary cs))

theorem instantiate_iff :
    Trace (instantiate home flag cs) s () t ↔ AnnexEval.Instantiated home flag cs s t := by
  rw [Trace,store_trace,instantiate_eq,AnnexEval.instantiate_iff]

end JsProof.Test262.AnnexEvalComposition
