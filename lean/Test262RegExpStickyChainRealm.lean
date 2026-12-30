import Test262RegExpLiveCursor
import Test262RegExpTemplateCall
import Test262RegExpModifierCreate
import Test262RegExpContextCall
import ObjectRegExpContextEntry

/-! One sticky receiver in a closed global Script. A constructor
and a literal share the same pattern compiler and lastIndex slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpStickyChain
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpLiveCursor (Placed place placed result)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpTemplate (site)
open RegExpModifier (createRx Entered entered)
open RegExpContext (Literal)

structure Bindings where
  receiver : String
  variables : Option (String × Text × String)
  deriving Lean.ToExpr

def Bindings.names (n : Bindings) :=
  match n.variables with
  | none => [n.receiver]
  | some (s,_,r) => [s,n.receiver,r]

def define : List String → World → Option World
  | [],h => some h
  | n :: ns,h => do define ns (← GlobalVar.introduce globalId h (key n))

inductive Defined : List String → World → World → Prop where
  | nil : Defined [] h h
  | cons : (∀ strict, GlobalVar.Introduced globalId strict h (key n) t) →
      Defined ns t u → Defined (n::ns) h u

theorem defined (ok : define ns h = some t) : Defined ns h t := by
  induction ns generalizing h with
  | nil => cases ok; exact .nil
  | cons n ns ih =>
    rw [define] at ok
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (GlobalVar.introduced hit) (ih tail)

def seed (n : Bindings) (h : World) : Option World :=
  match n.variables with
  | none => some h
  | some (s,v,_) => place h s (text v)

def Seeded (n : Bindings) (h t : World) :=
  match n.variables with
  | none => t = h
  | some (s,v,_) => Placed h s (text v) t

theorem seeded (ok : seed n h = some t) : Seeded n h t := by
  unfold seed at ok
  unfold Seeded
  cases e : n.variables <;> rw [e] at ok <;> first | exact placed ok | exact (Option.some.inj ok).symm

def source (n : Bindings) (p : Text) : RegExpModifier.Source := ⟨⟨p,some [121]⟩,n.variables.isSome⟩

structure Context where
  name : String
  id : ObjectId
  pattern : Literal
  scope : StringFlags.Scope

def create (n : Bindings) (p : Text) : Option (Context × World) := do
  let h ← define n.names RegExpTemplate.initial
  let t ← seed n h
  let (q,i,u) ← createRx ⟨t,{}⟩ (source n p)
  let z ← place u.heap n.receiver (.object i)
  return (⟨n.receiver,i,q,u.scope⟩,z)

def Created (n : Bindings) (p : Text) (x : Context) (h : World) :=
  ∃ a b u, Defined n.names RegExpTemplate.initial a ∧ Seeded n a b ∧
    Entered ⟨b,{}⟩ (source n p) x.pattern x.id u ∧
    Placed u.heap n.receiver (.object x.id) h ∧ x.scope = u.scope ∧ x.name = n.receiver ∧
    x.pattern.rule.sticky = true ∧ x.pattern.rule.global = false

theorem created (ok : create n p = some (x,h)) : Created n p x h := by
  unfold create at ok
  obtain ⟨a,decl,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,value,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨q,i,u⟩,made,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,set,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  have e := entered made
  obtain ⟨_,_,_,_,_,d,_⟩ := e.initialized
  obtain ⟨_,fs,_,same,_,_,_,g,y⟩ := d.exact
  change fs.map Char.toNat = [121] at same
  cases fs with
  | nil => cases same
  | cons f fs =>
    cases fs with
    | cons => cases (List.cons.inj same).2
    | nil =>
      have fy : f = 'y' := by rw [← Char.toNat_inj]; exact (List.cons.inj same).1
      subst f
      exact ⟨a,b,u,defined decl,seeded value,e,placed set,rfl,rfl,y,g⟩

end JsProof.Test262.RegExpStickyChain
