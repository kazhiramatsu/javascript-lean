import ObjectStringDispatchLaws
import ObjectStringLiteralPattern

/-! String.prototype.matchAll steps 1–4 for the two nullish pattern
values. Only the receiver is converted before RegExpCreate. Within
RegExpInitialize, undefined means the empty pattern and null has the
ordinary ToString result "null". Both are valid global patterns. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.MatchCreation
open Values (Text)

inductive Input where
  | undef | null
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.value : Input → Value
  | .undef => .undef
  | .null => .primitive .null

def Input.source : Input → Text
  | .undef => []
  | .null => [110,117,108,108]

def Input.request (arg : Input) (v : Value) : Protocol.Input :=
  ⟨.matchAll,v,arg.value,.undef⟩

theorem fallback {v : Value} (defined : nullish v = false) (arg : Input)
    (ops : Protocol.Ops S) (h : Heap S) (ed : Protocol.Edition) :
    Protocol.Executed ed ops (arg.request v) h (.normal none,h) := by
  apply Protocol.run_iff.mp
  cases arg <;> cases ed <;> rw [Protocol.run,Input.request] <;>
    dsimp only <;> rw [defined] <;> rfl

def Source (ops : Ops S) (h : Heap S) (arg : Input) :=
  (if arg.value = .undef then arg.source = []
   else Coerced ops h arg.value .string ops.codec.asText (.normal arg.source,h)) ∧
  arg.source.all LiteralPattern.plain = true ∧ Text.Representable arg.source

theorem source (ops : Ops S) (h : Heap S) (arg : Input) : Source ops h arg := by
  cases arg with
  | undef => exact ⟨rfl,rfl,allowed_iff.mp rfl⟩
  | null =>
    refine ⟨?_,rfl,allowed_iff.mp rfl⟩
    rw [ite_eq_right (show Input.null.value ≠ .undef by intro bad; cases bad)]
    exact coerce_iff.mp rfl

theorem primitive {s : Text} (ok : allowed s = true) (ops : Ops S) (h : Heap S) :
    toText ops h (.primitive (.text s)) = some (.normal s,h) := by
  have hit : ops.codec.asText (.primitive (.text s)) = some (.normal s) := by
    change (if allowed s then some (Completion.normal s) else none) = _
    rw [ite_eq_left ok]
  exact coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) hit)

end JsProof.Objects.Strings.MatchCreation
