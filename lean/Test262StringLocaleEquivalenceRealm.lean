import ObjectStringCollation
import Test262StringLocaleRealm

/-! The entry is selected from the String library. Immediate receivers
share the pristine heap. Boxed receivers use the ordinary String wrapper,
method inheritance, and the two state-threaded conversions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringLocaleEquivalence
open Objects
open Values (Text Number)
open StringScripts (World)
open Strings.Collation (Collator)
open StringCalls (ops)

def request : Properties.Statement :=
  ⟨["String","prototype"],"localeCompare",none,true,false,true⟩

def method : Properties.Method :=
  ⟨request.target,"localeCompare","localeCompare",1⟩

def site : StringMethodLoan.Site := ⟨PrimitiveHome.key "localeCompare",23⟩

def Listed := Properties.lookup (Properties.standard "String") request = some ⟨method,.method⟩ ∧
  Properties.Site.descriptor ⟨method,.method⟩ site.id = BoxedBrand.link site.id

theorem listed : Listed := ⟨rfl,rfl⟩

def initial : World :=
  let start := StringScripts.initial.setNode StringCalls.origin
    (StringScripts.boxPrototype StringCalls.origin [(site.key,BoxedBrand.link site.id)])
  {start with nodes := start.nodes ++ [{}]}

def literal (x : Text) := Objects.Value.primitive (.text x)
def boxed (x : Text) := StringCalls.converted true (.simple (.atom (.datum (.text x))))

def Passed (h : World) (r a : Objects.Value) (t : World) : Prop :=
  ∃ l x y u, StringMethodLoan.Resolved site h r l ∧
    Strings.Collation.Operands ops l r a x y u t ∧
    Strings.Collation.Equivalent x y ∧
    ∀ c : Collator, ∃ n, Strings.Collation.run c ops l r a = some (.ok n,t) ∧
      n.strictEqual (.ofNat 0) = true

theorem passed (read : StringMethodLoan.Resolved site h r l)
    (steps : Strings.Collation.Operands ops l r a x y u t)
    (same : Strings.Collation.Equivalent x y) : Passed h r a t :=
  ⟨l,x,y,u,read,steps,same,fun c => ⟨c.compare x y,steps.executes c,same.zero c⟩⟩

def issue (r a : Objects.Value) (h : World) : Option World := do
  let (.normal f,l) ← site.lookup h r | none
  if f = site.value ∧ Strings.nullish r = false then
    let (.normal x,u) ← Strings.toText ops l r | none
    let (.normal y,t) ← Strings.toText ops u a | none
    if Strings.Collation.equal x y then return t else none
  else none

theorem issued (ok : issue r a h = some t) : Passed h r a t := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f l =>
    split at rest
    next eq =>
      obtain ⟨rfl,required⟩ := eq
      obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next x u =>
        obtain ⟨_,second,last⟩ := Assign.bind_some_iff.mp rest
        split at last
        next y v =>
          split at last
          next same =>
            cases last
            exact passed (StringMethodLoan.resolved read)
              (x := x) (y := y) (u := u)
              ⟨required,Strings.coerce_iff.mp first,Strings.coerce_iff.mp second⟩
              (Strings.Collation.equivalent same)
          next => cases last
        next => cases last
      next => cases rest
    next => cases rest
  next => cases rest

def accepted (x y : Text) : Bool :=
  (Strings.allowed x && Strings.allowed y) && Strings.Collation.equal x y

theorem to_text (ok : Strings.allowed x = true) :
    Strings.Coerced ops initial (literal x) .string ops.codec.asText (.normal x,initial) := by
  refine .value (Conversion.Exotic.run_iff.mp rfl) ?_
  change (if Strings.allowed x then some (Objects.Completion.normal x) else none) = _
  exact ite_eq_left ok

theorem accepted_pair (ok : accepted x y = true) :
    Passed initial (literal x) (literal y) initial := by
  obtain ⟨input,same⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp input
  exact passed (StringMethodLoan.resolved rfl) (u := initial) (x := x) (y := y)
    ⟨rfl,to_text left,to_text right⟩ (Strings.Collation.equivalent same)

end JsProof.Test262.StringLocaleEquivalence
