import Test262ClassRegExpRead

/-!
ECMA-262 2025 §§22.2.3.2–3 and 22.2.4.1. A pristine constructor,
a distinct derived NewTarget and a fresh receiver. Absent flags contribute
the empty string. The shared construction operation's additional coercion
of that primitive empty string is proved to preserve the heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassRegExp
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded Probe)
open StringScripts (World getter)
open RegExpCursor (Context Method)
open RegExpSyntax (Literal)

open StringMatchIterator (ctor)
open StringScripts (proto)
open RegExpConstructor (Ops raw ready construct Constructed)

def atom (n : Nat) : Bool :=
  48 ≤ n && n ≤ 57 || 65 ≤ n && n ≤ 90 || 97 ≤ n && n ≤ 122

def patternText (s : Text) : Bool :=
  let letters := if s.reverse.head? = some 63 then s.reverse.tail.reverse else s
  !letters.isEmpty && letters.all atom && decide (s.length ≤ 24)

def compile (s : Text) : Option RegExpCore.Code := do
  guard (patternText s)
  let cs := s.map Char.ofNat
  let (pat,0,[]) ← RegExpSyntax.expression false cs.length .empty 0 cs | none
  return ⟨pat,0,false,false,false⟩

def child := RegExpCursor.initial.nodes.length
def derivedProto := child + 1

def constructorObj := proto ctor
  [(key "prototype",.data (.object derivedProto) false false false)]

def prototypeObj := proto StringFlags.prototype
  [(key "constructor",BoxedBrand.link child)]

def realm : World :=
  ((RegExpCursor.initial.allocate constructorObj).2.allocate prototypeObj).2

def ops : Ops StringScripts.State :=
  ⟨StringCalls.ops,child,derivedProto,getter,getter,3,fun _ => none,
   fun s f => f.isEmpty && (compile s).isSome⟩

def Links :=
  let pristine := RegExpCursor.initial
  let global := RegExpIterator.globalId
  Get getter pristine global (key "RegExp") (.object global) 3
    (.normal (.object ctor),pristine) ∧
  Get getter pristine ctor (key "prototype") (.object ctor) 3
    (.normal (.object StringFlags.prototype),pristine) ∧
  pristine.node child = none ∧
  realm.node child = some constructorObj ∧ constructorObj.prototype = some ctor ∧
  realm.node derivedProto = some prototypeObj ∧ prototypeObj.prototype = some StringFlags.prototype ∧
  Get getter realm child (key "prototype") (.object child) 3 (.normal (.object derivedProto),realm)

theorem links : Links :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩

theorem primitive_pattern (d : Datum) : ops.strings.isRegExp realm (.primitive d) =
    some (.normal false,realm) := rfl

theorem empty_flags (h : World) :
    Strings.Coerced ops.strings h (.primitive (.text [])) .string ops.strings.codec.asText
        (.normal [],h) := Strings.coerce_iff.mp rfl

def initialized : Objects.Object :=
  {StringFlags.literal with prototype := some derivedProto}

def create (d : Datum) : Option (Context × World) := do
  let (.normal m,h) ← construct ops [] (.primitive d) realm | none
  let s ← m.pattern
  let code ← compile s
  guard (decide (m.flags = some [] ∧ m.id = realm.nodes.length ∧ h.node m.id = some initialized))
  return (⟨m.id,code⟩,h)

def Created (d : Datum) (c : Context) (h : World) :=
  Links ∧ ops.strings.isRegExp realm (.primitive d) = some (.normal false,realm) ∧
  ∃ s, Constructed ops [] (.primitive d) realm (.normal (ready c.id s []),h) ∧
    compile s = some c.code ∧ c.slots c.id = some c.code ∧
    c.id = realm.nodes.length ∧ realm.node c.id = none ∧ h.node c.id = some initialized

theorem created {d c h} (ok : create d = some (c,h)) : Created d c h := by
  obtain ⟨⟨out,_⟩,ran,more⟩ := unpack ok
  cases out with
  | normal m =>
    obtain ⟨s,pattern,more⟩ := unpack more
    obtain ⟨code,compiled,more⟩ := unpack more
    obtain ⟨_,checked,done⟩ := unpack more
    obtain ⟨flags,slot,node⟩ := of_decide_eq_true (guarded checked)
    cases done
    refine ⟨links,primitive_pattern _,s,?_,compiled,Context.branded _,slot,?_,node⟩
    · have eq : m = ready m.id s [] := by
        cases m
        cases pattern
        cases flags
        rfl
      exact RegExpConstructor.construct_iff.mp
        (ran.trans (congrArg (fun m => some (Completion.normal m,h)) eq))
    · change realm.node m.id = none
      rw [slot]
      exact realm.allocate_fresh (raw derivedProto)
  | _ => cases more
end JsProof.Test262.ClassRegExp
