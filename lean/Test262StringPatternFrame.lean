import Test262StringPatternCall

/-! Bind the subject once. A var-bound regular expression is allocated
before method lookup and retained across calls. An inline literal is
evaluated after lookup and before the symbol call on each use. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPattern
open Objects
open Values (Text)
open StringScripts (World)
open RegExpProtocol (Instance)

structure Setup where
  text : Text
  receiver : Subject
  localRegExp : Option RegExpSyntax.Literal := none
  deriving Lean.ToExpr

structure Frame where
  value : Objects.Value
  prior : Option Instance

def prepare (p : Setup) : Option (Frame × World) := do
  guard (charRange p.text && p.text.length ≤ 192)
  let (v,h) ← make p.text p.receiver
  match p.localRegExp with
  | none => return (⟨v,none⟩,h)
  | some pat =>
    let (r,t) := create pat h
    return (⟨v,some r⟩,t)

inductive Opens (h : World) : Option RegExpSyntax.Literal → Option Instance → World → Prop where
  | none : Opens h none none h
  | some : Created pat h r t → Opens h (some pat) (some r) t

def Prepared (p : Setup) (f : Frame) (t : World) :=
  ∃ h, Made p.text p.receiver f.value h ∧ Opens h p.localRegExp f.prior t

theorem prepared (ok : prepare p = some (f,t)) : Prepared p f t := by
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,h⟩,recv,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  cases pre : p.localRegExp with
  | none =>
    rw [pre] at rest
    cases rest
    exact ⟨_,made recv,by rw [pre];exact .none⟩
  | some pat =>
    rw [pre] at rest
    cases rest
    exact ⟨h,made recv,by rw [pre];exact .some (created pat h)⟩

def call (m : Method) (f : Frame) (h : World) (p : Pattern) :
    Option (Objects.Value × World) := do
  let (.normal (.object i),t) ← m.lookup h f.value | none
  guard (decide (i = m.owner))
  let (.normal v,u) ← perform m f.prior t f.value p | none
  return (v,u)

def Called (m : Method) (f : Frame) (h : World) (p : Pattern) (v : Objects.Value) (u : World) :=
  ∃ t, Selected m h f.value t ∧ Performed m f.prior t f.value p (.normal v,u)

theorem called (ok : call m f h p = some (v,u)) : Called m f h p v u := by
  obtain ⟨⟨c,t⟩,read,ok⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal value =>
    cases value with
    | object i =>
      obtain ⟨_,id,rem⟩ := Assign.bind_some_iff.mp ok
      have eq : i = m.owner := of_decide_eq_true (GeneratorMeta.guarded id)
      subst i
      obtain ⟨⟨a,_⟩,hit,done⟩ := Assign.bind_some_iff.mp rem
      cases a <;> cases done
      exact ⟨t,selected read,performed hit⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.StringPattern
