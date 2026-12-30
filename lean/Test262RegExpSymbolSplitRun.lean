import Test262RegExpSymbolSplitJSON

/-! Run the actual @@split call, store its array, then resolve JSON
and read the binding anew for each serialization. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpSymbolSplit
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open RegExpSymbolCall (Header binding prepare Prepared prepared encodePath)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpModifier (Source createRx entered Entered)
open RegExpContext (Literal)
open RegExpTemplate (text)

structure Program where
  header : Header
  rows : List Row
  deriving Lean.ToExpr

def produce (b : Header) (h : World) (x : Row) : Option (ObjectId × World) := do
  let (_,rx,u) ← createRx ⟨h,{}⟩ x.source
  let g ← place u.heap b.names.rx (.object rx)
  if (binding b.names.rx (.object rx)).check g &&
      resolve g (RegExpProtocol.Kind.split.path rx) then
    let (j,t) ← splitCall x u.scope rx g
    let z ← place t b.names.answer (.object j)
    if resolve z encodePath && (binding b.names.answer (.object j)).check z then
      some (j,z)
    else none
  else none

def step (b : Header) (h : World) (x : Row) : Option World := do
  let (j,z) ← produce b h x
  emit j z x.expected

def Step (b : Header) (h : World) (x : Row) (out : World) :=
  ∃ p rx u g j t z, Entered ⟨h,{}⟩ x.source p rx u ∧
    Placed u.heap b.names.rx (.object rx) g ∧ (binding b.names.rx (.object rx)).Read g ∧
    Resolved g (RegExpProtocol.Kind.split.path rx) ∧ Split x u.scope rx g j t ∧
    Placed t b.names.answer (.object j) z ∧ Resolved z encodePath ∧
    (binding b.names.answer (.object j)).Read z ∧ Emitted j z x.expected out

theorem stepped (ok : step b h x = some out) : Step b h x out := by
  obtain ⟨⟨key,world⟩,prior,after⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,rx,u⟩,made,next⟩ := Assign.bind_some_iff.mp prior
  obtain ⟨g,assign,rest⟩ := Assign.bind_some_iff.mp next
  split at rest
  next ready =>
    obtain ⟨receiver,method⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨⟨j,t⟩,call,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨z,write,done⟩ := Assign.bind_some_iff.mp last
    split at done
    next hit =>
      have eq := Option.some.inj done
      have a := congrArg Prod.fst eq
      have b' := congrArg Prod.snd eq
      change j = key at a
      change z = world at b'
      subst key world
      obtain ⟨json,arg⟩ := Bool.and_eq_true_iff.mp hit
      have run := separated call
      obtain ⟨_,_,_,_,_,origin⟩ := separated call
      exact ⟨p,rx,u,g,j,t,z,entered made,placed assign,Lookup.read receiver,resolved method,
        run,placed write,resolved json,Lookup.read arg,emitted origin after⟩
    next => cases done
  next => cases rest

def execute (b : Header) : World → List Row → Option World
  | h,[] => some h
  | h,x::xs => do execute b (← step b h x) xs

inductive Ran (b : Header) : World → List Row → World → Prop where
  | done : Ran b h [] h
  | next : Step b h x u → Ran b u xs t → Ran b h (x::xs) t

theorem ran (hit : execute b h xs = some t) : Ran b h xs t := by
  induction xs generalizing h with
  | nil => cases hit;exact .done
  | cons x xs ih =>
    obtain ⟨u,call,tail⟩ := Assign.bind_some_iff.mp hit
    exact .next (stepped call) (ih tail)

def run (p : Program) : Option World := do
  let h ← prepare p.header
  execute p.header h p.rows

def check (p : Program) := (decide (p.header.kind = .split) && !p.rows.isEmpty) && (run p).isSome

def Verified (p : Program) := p.header.kind = .split ∧ p.rows.isEmpty = false ∧
  ∃ h t, Prepared p.header h ∧ Ran p.header h p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨start,done⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨kind,valid⟩ := Bool.and_eq_true_iff.mp start
  cases hit : run p with
  | none => rw [hit] at done;cases done
  | some t =>
    obtain ⟨h,head,worked⟩ := Assign.bind_some_iff.mp hit
    exact ⟨of_decide_eq_true kind,(by cases e : p.rows.isEmpty <;> rw [e] at valid <;> first | rfl | cases valid),h,t,
      prepared head,ran worked⟩

end JsProof.Test262.RegExpSymbolSplit
