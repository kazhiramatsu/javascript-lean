import Test262RegExpResultFields

/-! Construct a fresh matcher, allocate the ordinary result and
install a fresh function capturing that result by identity. The
surrounding grammar keeps both names immutable after installation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpResult
open Objects
open StringScripts (World proto getter)
open RegExpMatchReject (put written)
open RegExpIterator (functionPrototype)
open StringMatchIterator (builtinExec)

structure Context where
  source : RegExpProtocol.Instance
  result : ObjectId
  fn : ObjectId
  methods : StringCast.Registry
  poisons : List ObjectId

def Context.rx (x : Context) := x.source.context.id

def start (h : World) : Frame := ⟨⟨h,[]⟩,[]⟩

def closure (x : Frame) := x.heap.allocate (proto functionPrototype)

def setup (pat : RegExpSyntax.Literal) (fields : Fields) : Option (Context × World) := do
  let (c,h) := RegExpCursor.create pat RegExpProtocol.initial
  let (i,x) ← literal entry (start h) fields
  let (fn,t) := closure x
  if fn = builtinExec then none
  else
    let u ← put t c.id RegExpExec.execKey (.object fn)
    return (⟨⟨c,pat.flags⟩,i,fn,x.env.methods,x.poisons⟩,u)

def Ready (pat : RegExpSyntax.Literal) (fields : Fields) (c : Context) (u : World) :=
  ∃ h x t, RegExpCursor.create pat RegExpProtocol.initial = (c.source.context,h) ∧
    c.source.flags = pat.flags ∧ Literal entry (start h) fields c.result x ∧
    closure x = (c.fn,t) ∧ x.heap.node c.fn = none ∧ c.fn ≠ builtinExec ∧
    c.methods = x.env.methods ∧ c.poisons = x.poisons ∧
    Objects.Set getter t c.rx RegExpExec.execKey (.object c.fn) (.object c.rx) 3 (.normal true,u)

theorem ready (ok : setup pat fields = some (c,u)) : Ready pat fields c u := by
  rw [setup] at ok
  dsimp only at ok
  obtain ⟨⟨i,x⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next => cases rest
  next fresh =>
    obtain ⟨t,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨_,x,_,rfl,rfl,built made,rfl,x.heap.allocate_fresh (proto functionPrototype),
      fresh,rfl,rfl,written set⟩

end JsProof.Test262.RegExpResult
