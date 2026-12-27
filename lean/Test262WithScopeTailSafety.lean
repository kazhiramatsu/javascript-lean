import Test262WithScopeTail

/-!
All effective writes are confined to preexisting non-index globals. In
particular they cannot vary the object chosen for a later with, or the
keys and values visible through that object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
def Context.Safe (ctx : Context) (w : Write) : Prop :=
  w.name ≠ ctx.index ∧
  ctx.source.any (fun x => x == w.name) = false ∧
  WithScope.Cells.find ctx.cells w.name = none ∧
  (WithScope.Cells.find ctx.globals w.name).isSome = true

variable {ctx : Context} {item : String} {writes : Writes} {w : Write}
  {sink : Sink} {rhs : Right} {b : Stmt} {order : List String}

theorem write_safe (ok : ctx.write sink rhs = some writes)
    (hit : w ∈ writes) : ctx.Safe w := by
  rw [Context.write] at ok
  obtain ⟨x,_,ok⟩ := unpack ok
  obtain ⟨_,neq,ok⟩ := unpack ok
  obtain ⟨v,_,ok⟩ := unpack ok
  cases h : WithScope.Cells.find ctx.cells x <;> rw [h] at ok
  · obtain ⟨_,stable,ok⟩ := unpack ok
    obtain ⟨_,global,ok⟩ := unpack ok
    cases ok
    cases hit with
    | head =>
      have ne : x ≠ ctx.index := by
        intro same
        have impossible := guarded neq
        change (!decide (x = ctx.index)) = true at impossible
        rw [decide_eq_true same] at impossible
        cases impossible
      exact ⟨ne,(Bool.not_eq_true' _).mp (guarded stable),h,guarded global⟩
    | tail _ mem => cases mem
  · obtain ⟨_,_,ok⟩ := unpack ok
    cases ok; cases hit

theorem emit_safe (ok : ctx.emit item b = some writes)
    (hit : w ∈ writes) : ctx.Safe w := by
  induction b generalizing writes <;> try cases ok
  case skip => cases hit
  case declare => cases hit
  case seq a b ih jh =>
    rw [Context.emit] at ok
    obtain ⟨u,left,ok⟩ := unpack ok
    obtain ⟨v,right,ok⟩ := unpack ok
    cases ok
    cases List.mem_append.mp hit with
    | inl inRight => exact jh right inRight
    | inr inLeft => exact ih left inLeft
  case branch cond b ih =>
    rw [Context.emit] at ok
    obtain ⟨yes,_,ok⟩ := unpack ok
    cases yes with
    | true => exact ih ok hit
    | false => cases ok; cases hit
  case put => exact write_safe ok hit

theorem projection_safe (ok : ctx.compile order = some writes) (hit : w ∈ writes) :
    ctx.Safe w := by
  obtain ⟨_,_,_,row,entry⟩ := (generated ok).mp hit
  exact emit_safe row entry

theorem last_not_required {p : Plan} {x} :
    p.lookup writes none p.ctx.index = none ∧
      p.lookup writes (some x) p.ctx.index = some x := by
  constructor <;> rw [Plan.lookup,show (p.ctx.index == p.ctx.index) = true from decide_eq_true rfl] <;> rfl
end JsProof.Test262.WithScopeTail
