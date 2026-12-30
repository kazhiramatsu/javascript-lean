import Test262RegExpLiveCursorConversion

/-! Symbol.match takes the non-global branch chosen by the original
flags. RegExpExec resolves the inherited intrinsic before entering the
conversion hook. That hook may make the inner search global. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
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
open RegExpRecompile (original codes ports ReadsFlags readsFlags)
open RegExpReload (dispatch Ran)
open Objects.RegExpMatches (request)

def flags (p : Parsed) := codes (original p)

def library (x : Hook) (p : Parsed) (m : Machine) : Objects.RegExpMatches.Ops State where
  exec := dispatch (engine x p) m builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := 1
  budget := fun _ => 1

def available (x : Hook) (p : Parsed) (m : Machine) (s : Text) :=
  Strings.allowed s && Strings.allowed (flags p) && !(request x.id s (flags p)).global &&
    ports m x.id && decide (search m.heap x.id RegExpExec.execKey 3 =
      some (some ⟨StringFlags.prototype,BoxedBrand.link builtinExec⟩))

structure Ready (x : Hook) (p : Parsed) (m : Machine) (s : Text) : Prop where
  slot : m.slots x.id = some p
  subject : Text.Representable s
  converted : Text.Representable (flags p)
  single : (request x.id s (flags p)).global = false
  read : ReadsFlags m x.id (original p)
  exec : RegExpExec.Read (library x p m).exec m.heap x.id RegExpExec.execKey
    (.normal (.object builtinExec),m.heap)

theorem ready {m : Machine} (slot : m.slots x.id = some p)
    (ok : available x p m s = true) : Ready x p m s := by
  obtain ⟨a,method⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,path⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨c,no⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨arg,seen⟩ := Bool.and_eq_true_iff.mp c
  refine ⟨slot,Strings.allowed_iff.mp arg,Strings.allowed_iff.mp seen,?_,
    readsFlags _ path,⟨_,search_iff.mpr (of_decide_eq_true method),.data⟩⟩
  cases h : (request x.id s (flags p)).global with
  | false => rfl
  | true => rw [h] at no; cases no

theorem dynamic (prior : Ready x p m s) (ran : Ran (engine x p) m x.id s out) :
    RegExpExec.Executes (library x p m).exec m.heap x.id s out :=
  (RegExpReload.dynamic (e := engine x p) (m := m) (fn := builtinExec) prior.exec).mpr ran

theorem cast_text {ops : Strings.Ops State} (ok : Text.Representable s) :
    Strings.Coerced ops h (text s) .string ops.codec.asText (.normal s,h) :=
  Strings.coerce_iff.mp (Strings.Composition.as_text ok ops h)

theorem matched (prior : Ready x p m s)
    (ran : Ran (engine x p) m x.id s (.normal v,t)) :
    Objects.RegExpMatches.Executed (library x p m) m.heap (.object x.id) (text s)
      (.normal (RegExpUnit.external v),t) := by
  refine .normal (cast_text prior.subject) (.normal prior.read (.normal
    (cast_text prior.converted) ?_))
  unfold Objects.RegExpMatches.Chosen
  dsimp only
  have no := prior.single
  unfold flags at no
  rw [no,ite_eq_right (by decide)]
  exact .normal (dynamic prior ran) rfl

end JsProof.Test262.RegExpLiveCursor
