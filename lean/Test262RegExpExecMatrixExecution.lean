import Test262RegExpExecMatrixBranch

/-! RegExpBuiltinExec performs ToLength even when the cursor
is subsequently ignored. The expected result only enters after
execution and cannot configure the replacement descriptor. -/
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

def call (a : Pair) (x : Option Hook) (s : Text) (h : World) (fail : Bool) : Option World := do
  if (fail = true → kind.check h = true) ∧ (Method.exec.lookup a.j).check h = true then
    let o := operations a x
    let (.normal arg,u) ← Strings.toText o.strings h (text s) | none
    let (c,t) ← Objects.RegExpContext.run o a.second.rule u a.j arg
    match c,fail with
    | .normal _,false | .typeError,true => some t
    | _,_ => none
  else none

def Response (fail : Bool) : Objects.Completion RegExpCore.AnswerId → Prop
  | .normal _ => fail = false
  | .typeError => fail = true
  | .throwValue _ => False

structure Called (a : Pair) (x : Option Hook) (s : Text) (h : World) (fail : Bool)
    (t : World) : Prop where
  error : fail = true → kind.Read h
  method : (Method.exec.lookup a.j).Read h
  result : ∃ v u c, Strings.Coerced (operations a x).strings h (text s) .string
    (operations a x).strings.codec.asText (.normal v,u) ∧
    Objects.RegExpContext.Executed (operations a x) a.second.rule u a.j v (c,t) ∧ Response fail c

theorem called (ok : call a x s h fail = some t) : Called a x s h fail t := by
  unfold call at ok
  split at ok
  next yes =>
    obtain ⟨⟨c,u⟩,str,tail⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError | throwValue => cases tail
    | normal arg =>
      obtain ⟨⟨c,z⟩,hit,done⟩ := Assign.bind_some_iff.mp tail
      refine ⟨fun bad => Lookup.read (yes.1 bad), Lookup.read yes.2, arg,u,c,
        Strings.coerce_iff.mp str,?_⟩
      cases c <;> cases fail <;> cases done <;> exact ⟨Objects.RegExpContext.run_iff.mp hit,rfl⟩
  next => cases ok

def expected (x : Row) : Mode → Number
  | .basic => x.result.value
  | .fixed => x.cursor.value
  | .changing b => b.expected.value

def finalFlag (t : World) : Mode → Bool
  | .changing b => decide (localVar t "called" = some (boolean b.after))
  | _ => true

def FinalFlag (t : World) (m : Mode) : Prop :=
  match m with
  | .changing b => marked t b.after
  | _ => True

theorem final_mark (ok : finalFlag t m = true) : FinalFlag t m := by
  cases m with
  | basic | fixed => trivial
  | changing b =>
    change localVar t "called" = some (boolean b.after)
    exact of_decide_eq_true ok

def execute (r : Row) (m : Mode) : Option World := do
  let a ← copied ⟨initial,{}⟩ r.request
  let (x,h) ← setup a.j r.cursor.value a.final.heap m
  let (fail,u) ← branch a h m
  let t ← call a x r.input u fail
  if read t a.j lastKey (.number (expected r m)) && finalFlag t m &&
      decide (t.node a.i = some StringFlags.literal) then some t else none

structure Finished (r : Row) (m : Mode) (t : World) : Prop where
  steps : ∃ a x h fail u, Cloned ⟨initial,{}⟩ r.request a ∧
    Prepared a.j r.cursor.value a.final.heap m x h ∧ Branch a h m fail u ∧
    Called a x r.input u fail t ∧ Saw t a.j lastKey (.number (expected r m)) ∧
    t.node a.i = some StringFlags.literal
  closure : FinalFlag t m

theorem finished (ok : execute r m = some t) : Finished r m t := by
  unfold execute at ok
  obtain ⟨a,copy,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,h⟩,set,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨b,u⟩,test,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp tail
  split at done
  next yes =>
    cases done
    obtain ⟨both,node⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨cursor,flag⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨⟨a,x,h,b,u,cloned copy,prepared set,taken test,called hit,
      saw cursor,of_decide_eq_true node⟩,final_mark flag⟩
  next => cases done

end JsProof.Test262.RegExpExecMatrix
