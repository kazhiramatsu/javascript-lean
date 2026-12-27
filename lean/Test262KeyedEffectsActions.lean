import Test262KeyedEffectsState

/-!
A has branch can fall through after a mutation. The next branch sees
the changed receiver. Iterator result accessors read done before value,
while a data-property initializer executes even on a final done result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Probed (v : V) (fallback : Reply) : Effects → List Arm → Bool → Effects → Prop
  | ending : result v fallback = some b → Probed v fallback s [] b s
  | skip : ObjectBox.strict v (.primitive a.matchValue) = false →
      Probed v fallback s rest b z → Probed v fallback s (a::rest) b z
  | returned : ObjectBox.strict v (.primitive a.matchValue) = true →
      PerformedAll s a.effects z → a.stop = some reply → result v reply = some b →
      Probed v fallback s (a::rest) b z
  | next : ObjectBox.strict v (.primitive a.matchValue) = true →
      PerformedAll s a.effects t → a.stop = none →
      Probed v fallback t rest b z → Probed v fallback s (a::rest) b z

variable {v : V} {fallback : Reply} {s t z : Effects} {b : Bool} {arms : List Arm}

theorem branch_sound (ok : branch v fallback s arms = some (b,z)) :
    Probed v fallback s arms b z := by
  induction arms generalizing s with
  | nil =>
    obtain ⟨_,done,endEq⟩ := unpack ok
    cases endEq;exact .ending done
  | cons a rest ih =>
    rw [branch] at ok
    cases eq : ObjectBox.strict v (.primitive a.matchValue) with
    | false =>
      rw [eq] at ok
      exact .skip eq (ih ok)
    | true =>
      rw [ite_eq_left eq] at ok
      dsimp only at ok
      cases stop : a.stop with
      | none =>
        rw [stop] at ok
        exact .next eq (edits_iff.mp rfl) stop (ih ok)
      | some reply =>
        rw [stop] at ok
        obtain ⟨_,done,endEq⟩ := unpack ok
        cases endEq
        exact .returned eq (edits_iff.mp rfl) stop done

theorem has_sound {f : Has} (ok : has f s v = some (b,z)) :
    ∃ t, PerformedAll s f.before t ∧ Probed v f.fallback t f.arms b z :=
  ⟨_,edits_iff.mp rfl,branch_sound ok⟩

def atSlot : List α → Nat → Option α
  | [], _ => none
  | x::_, 0 => some x
  | _::xs, i+1 => atSlot xs i

def beginKeys (arg : Protocol) (s : Effects) : Option Effects := do
  guard (!s.opened)
  let t := applyAll s arg.callKeys
  let u := {t with opened := true}
  match arg.feed with
  | .forbidden => none
  | .tracing obs => return u.log obs.readNext
  | _ => return u

abbrev Pull := Option V × Effects

def traceStep (obs : Traced) (s : Effects) : Pull :=
  let t := (s.log obs.callNext).log obs.readDone
  match atSlot obs.values s.index with
  | some d => (some (.primitive d),(t.log obs.readValue).next)
  | none => (none,t.finish)

def counted (vs : List Datum) (s : Effects) : Pull :=
  match atSlot vs s.index with
  | some d => (some (.primitive d),s.next)
  | none => (none,s.next.finish)

def changeStep (source : Changing) (s : Effects) : Pull :=
  let t := if source.onlyFirst && s.index != 0 then s else applyAll s source.thenDo
  let done := decide (s.index ≥ source.limit.getD source.values.length)
  let v := (atSlot source.values s.index).getD .undef
  if done then (none,t.next.finish) else (some (.primitive v),t.next)

def genStep (ys : List (List Edit × Datum)) (s : Effects) : Pull :=
  match atSlot ys s.index with
  | none => (none,s.finish)
  | some (es,v) => (some (.primitive v),(applyAll s es).next)

def pull (feed : Feed) (s : Effects) : Option Pull := do
  guard (s.opened && !s.closed && decide (s.index < 2^53-1))
  match feed with
  | .forbidden | .failingGenerator => none
  | .generator ys => return genStep ys s
  | .changing source => return changeStep source s
  | .tracing obs => return traceStep obs s
  | .counting vs => return counted vs s

def close (feed : Feed) (s : Effects) : Option Effects := do
  guard (s.opened && !s.closed && decide (s.returns < 2^53-1))
  match feed with
  | .counting _ => return {s.finish with returns := s.returns+1}
  | _ => return s.finish

def hooks (arg : Protocol) : Keyed.Combine.Hooks Effects :=
  ⟨Effects.live,has arg.has,beginKeys arg,pull arg.feed,close arg.feed⟩
end JsProof.Test262.KeyedEffects
