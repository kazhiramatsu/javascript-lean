import ObjectRegExpMutableSnapshot
import Test262RegExpCompileSplitRun

/-! Every successful split has a saved matcher before the first
ToUint32 operation. The receiver's source at the end of IsRegExp
determines that saved pattern. This fact is independent of the value
obtained from @@match and every subsequent limit conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileSplit
open Objects
open StringScripts (World matchKey)
open RegExpMatchAll (Matcher)
open Values (Text)

def Snapshot (x : Site) (h : World) (f : Text) (m : Matcher) :=
  ∀ v u s, Get x.getter h x.receiver matchKey (.object x.receiver) 3 (.normal v,u) →
    current u = some s →
    m.pattern = some s ∧ m.flags = some f ∧ accepts s f = true

theorem snapshot {x : Site} (made : x.clone h c i f = some (.normal m,t)) :
    Snapshot x h f m := by
  obtain ⟨rfl,rfl,_⟩ := cloned made
  intro v u s read known
  have got := RegExpConstructor.snapshot ((selected read known).mp made)
  exact ⟨got.1,got.2.1,got.2.2.1⟩

theorem from_getter {x : Site}
    (made : x.clone h c i f = some (.normal m,t))
    (read : Get x.getter h x.receiver matchKey (.object x.receiver) 3 (.normal v,u))
    (ran : Invoked x h (.object x.receiver) [] u) :
    m.pattern = some x.pattern := by
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := ran.compiled
  exact (snapshot made v u _ read (eq ▸ (remembered _ _).1)).1

def BeforeLimit (x : Site) (v : Objects.Value) (t : World) :=
  ∃ h c s f m w i u,
    x.clone h c x.receiver (RegExpSplit.sticky f) = some (.normal m,w) ∧
    Snapshot x h (RegExpSplit.sticky f) m ∧
    RegExpMatches.allocate 1 w = (i,u) ∧ v = .object i ∧
    RegExpSplit.Restricted x.ops s f m i x.limit u (.normal v,t)

theorem before_limit {x : Site}
    (ran : RegExpSplit.Applied x.ops h (.object x.receiver) arg x.limit (.normal v,t)) :
    BeforeLimit x v t := by
  obtain ⟨rx,s,_,c,_,_,_,f,h₄,m,w,i,u,eq,_,_,_,_,ctor,alloc,_,_,identity,last⟩ :=
    RegExpSplit.origin ran
  cases eq
  exact ⟨h₄,c,s,f,m,w,i,u,ctor,snapshot (x := x) ctor,alloc,identity,last⟩

theorem order (run : Ran p x h done) :
    ∃ i t, BeforeLimit x (.object i) t ∧ current t = some p.replacement := by
  obtain ⟨_,_,_,i,t,_,ran,_,changed,_⟩ := run
  exact ⟨i,t,before_limit ran,changed⟩

end JsProof.Test262.RegExpCompileSplit
