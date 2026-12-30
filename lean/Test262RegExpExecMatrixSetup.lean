import Test262RegExpExecMatrixRealm

/-! Three preparations share the same input row. The plain write
and the descriptor form both preserve signed zero. The object form
captures the primitive cursor as the future return value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecMatrix
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (lockWith LockedWith lockedWith)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpClosures (localVar write read_back)
open RegExpCopy (Request Pair copied Cloned cloned)
open RegExpStrictReset (initial kind paths)
open RegExpCursor (Method)
open RegExpFlags (Flag)
open RegExpTemplate (text)

inductive Mode where
  | basic
  | fixed
  | changing (body : Body)
  deriving Lean.ToExpr

def setup (i : ObjectId) (n : Number) (h : World) :
    Mode → Option (Option Hook × World)
  | .basic => do
    let t ← put h i lastKey (.primitive (.number n))
    return (none,t)
  | .fixed => do
    let t ← define h i n
    return (none,t)
  | .changing b => do
    let (j,t) := (mark h b.start).allocate (proto 0)
    let (fn,u) := t.allocate (proto functionPrototype)
    let a ← put (u.setNode j (RegExpLiveCursor.literal fn)) i lastKey (.object j)
    return (some ⟨i,j,fn,b,n⟩,a)

inductive Prepared (i : ObjectId) (n : Number) (h : World) :
    Mode → Option Hook → World → Prop where
  | basic : Objects.Set StringScripts.getter h i lastKey (.primitive (.number n))
      (.object i) 3 (.normal true,t) → Prepared i n h .basic none t
  | fixed : Defined h i n t → Prepared i n h .fixed none t
  | changing {b : Body} :
      marked (mark h b.start) b.start →
      (mark h b.start).allocate (proto 0) = (j,t) →
      t.allocate (proto functionPrototype) = (fn,u) →
      (mark h b.start).node j = none → t.node fn = none →
      Objects.Set StringScripts.getter (u.setNode j (RegExpLiveCursor.literal fn)) i lastKey
        (.object j) (.object i) 3 (.normal true,a) →
      Prepared i n h (.changing b) (some ⟨i,j,fn,b,n⟩) a

theorem prepared (ok : setup i n h m = some (x,a)) : Prepared i n h m x a := by
  cases m <;> rw [setup] at ok
  case basic =>
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .basic (written hit)
  case fixed =>
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .fixed (defined hit)
  case changing b =>
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .changing (set_mark _ _) rfl rfl ((mark h b.start).allocate_fresh (proto 0))
      (((mark h b.start).allocate (proto 0)).2.allocate_fresh (proto functionPrototype)) (written hit)

def operations (a : Pair) (x : Option Hook) : RegExpUnit.Ops State :=
  let core := {RegExpSteps.ops with getter := StringFlags.getter a.final.scope}
  match x with
  | none => core
  | some v => {core with strings.conversion :=
      ⟨StringScripts.lookup,fun _ f => decide (f = .object v.fn),invoke v⟩}

theorem callback {a : Pair} {v : Hook}
    (ok : (operations a (some v)).strings.conversion.call h f r args = some out) :
    Invoked v h f r args out := invoked ok

end JsProof.Test262.RegExpExecMatrix
