import Test262DateSetterEffectsApply
import ObjectDateArgumentValue

/-! A complete setter call changes the freshly created Date slot
without any change to an earlier object's slots or ordinary properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

structure Post (w : W) (i : ObjectId) (xs : List Input) (t : W) : Prop where
  active : Active t
  invalid : Holds table.realm t i .invalid
  effects : t.heap.extra = JsProof.Test262.DateSetterEffects.effects w.heap.extra xs
  heap : t.heap.nodes = w.heap.nodes
  frame : ∀ j, j ≠ i → t.internal j = w.internal j

variable {w u t : W} {env : Scope} {xs : List Input} {vs : List V} {i : ObjectId}
  {bad : Bool} {k : Setter}

theorem finishCall (live : Active w) (obj : Holds table.realm w i (seed bad))
    (bound : Bound w env xs vs) (nonempty : 0 < xs.length) (fits : xs.length ≤ k.arity) :
    ∃ t, Issued env w i vs bad k t ∧ Post w i xs t := by
  have walk := visits live bound
  have ready : Active (after w xs) := live.replace _
  have held : Holds table.realm (after w xs) i (seed bad) := ⟨obj.node,obj.slot,obj.valid⟩
  cases k with
  | regular utc f =>
    have frame := (result bad f).frame (after w xs) i
    exact ⟨_,regular obj bound walk nonempty fits,activeAfter ready held _,slot held _,
      congrArg Heap.extra frame.1,(congrArg Heap.nodes frame.1).trans rfl,frame.2.1⟩
  | legacy =>
    exact ⟨_,legacy live obj bound walk nonempty fits,ready.put held _,
      ⟨held.node,(after w xs).put_here _ _,trivial⟩,rfl,rfl,
      fun _ ne => (after w xs).put_other ne _⟩

def Preserve (w t : W) := ∀ j o, w.heap.node j = some o →
  t.heap.node j = some o ∧ t.internal j = w.internal j

theorem Preserve.trans (one : Preserve w u) (two : Preserve u t) : Preserve w t :=
  fun j o h => let x := one j o h; let y := two j o x.1; ⟨y.1,y.2.trans x.2⟩

theorem Post.preserves (p : Post u i xs t) (ext : w.extendsHeap u) (fresh : w.heap.node i = none) :
    Preserve w t := by
  intro j o old
  have diff : j ≠ i := by intro e;rw [e,fresh] at old;cases old
  have initial := ext.2 _ _ old
  refine ⟨?_,(p.frame _ diff).trans initial.2⟩
  rw [Heap.node,p.heap]
  exact initial.1

def initialValue (bad : Bool) : V :=
  if bad then nan else .primitive (.number .posZero)

theorem interpreted (bad : Bool) :
    Argument.Interpreted (initialValue bad) (.normal (seed bad)) := by
  cases bad <;> exact Argument.primitive_iff.mp rfl

structure Transition (w : W) (bad : Bool) (k : Setter) (xs : List Input) (t : W) : Prop where
  input : Argument.Interpreted (initialValue bad) (.normal (seed bad))
  executed : ∃ i m vs u env,
    DateRealm.Created table.realm w (seed bad) i m ∧ Resolved m i k ∧
    Installed m (fun _ => none) xs vs u env ∧ Bound u env xs vs ∧
    Visits env u xs vs (after u xs) ∧ Issued env u i vs bad k t ∧ Post u i xs t
  active : Active t
  registers : t.heap.extra = effects w.heap.extra xs
  log : t.heap.extra.trace = (events xs).reverse ++ w.heap.extra.trace
  frame : Preserve w t

theorem transition (live : Active w) (bad : Bool)
    (nonempty : 0 < xs.length) (fits : xs.length ≤ k.arity) :
    ∃ t, Transition w bad k xs t := by
  obtain ⟨i,m,created⟩ := DateRealm.create live.ready.base.base (valid bad)
  have ready := live.kept created.extendsOld
  have method := resolved (k:=k) ready created.holds (Nat.lt_of_lt_of_le nonempty fits)
  obtain ⟨vs,u,env,installed,ext,_,bound⟩ := install m (fun _ => none) xs
  have active := ready.kept ext
  obtain ⟨t,issued,post⟩ := finishCall (k:=k) active
    (AnnexDate.keep created.holds ext) bound nonempty fits
  have before := World.append created.extendsOld ext
  have reg := post.effects.trans (congrArg (fun r => effects r xs) before.1)
  exact ⟨t,interpreted bad,⟨i,m,vs,u,env,created,method,installed,bound,visits active bound,
    issued,post⟩,post.active,reg,(congrArg Registers.trace reg).trans (trace _ _),
    post.preserves before created.fresh⟩

end JsProof.Test262.DateSetterEffects
