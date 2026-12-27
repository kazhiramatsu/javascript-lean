import Test262EnumerateProxyState

/-!
Source-level certificates. The trap enters only through the selected
handler and the original target argument. The subsequent internal-method
trace must be an execution of the ordinary enumeration machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateProxy
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input Atom Command World Context Trace)
structure Ready (p : Program) (h : World) (c : Call) : Prop where
  allocated : construct h p = some (c.slots,c.start)
  checked : validate p c.slots c.start = true
  evaluated : p.body.evaluate c.start = some (c.result,c.after)

variable {p : Program} {h : World} {c : Call}

theorem prepare_iff : prepare p h = some c ↔ Ready p h c := by
  rw [prepare]
  constructor
  · intro ok
    obtain ⟨⟨s,u⟩,made,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨⟨result,t⟩,run,ok⟩ := unpack ok
    cases ok
    exact ⟨made,guarded valid,run⟩
  · intro ok
    cases c with
    | mk slots start result after =>
      refine repack ok.allocated ?_
      refine repack (x := ()) ?_ ?_
      · change (guard (validate p _ _) : Option Unit) = _
        rw [ok.checked]
        rfl
      exact repack ok.evaluated rfl

theorem Ready.trapped (ok : Ready p h c) :
    Objects.Enumerate.Trapped c.hooks c.start c.start c.slots.proxy
      c.slots.target c.slots.handler c.slots.fn := by
  obtain ⟨rest,_⟩ := Bool.and_eq_true_iff.mp ok.checked
  obtain ⟨rest,_⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨different,chosen⟩ := Bool.and_eq_true_iff.mp rest
  constructor
  · exact ite_eq_left (Eq.refl _)
  · exact ite_eq_right (of_decide_eq_true different)
  · change (Objects.Completion.normal (method c.start c.slots.handler),c.start) = _
    rw [of_decide_eq_true chosen]

theorem Call.reply (c : Call) :
    c.hooks.keys c.start c.slots.fn c.slots.handler c.slots.target =
      (c.result.convert,c.after) :=
  ite_eq_left ⟨rfl,rfl,rfl⟩

def Successful (p : Program) (r : Report) : Prop :=
  ∃ h, Test262.Enumerate.Ran Test262.Enumerate.initial p.setup h ∧
    Ready p h r.call ∧
    Objects.Enumerate.Enumerates r.call.ops r.call.start p.method
      (.object r.call.slots.proxy) r.trace ∧
    finish r.call r.trace p.expected = some r.finalState

theorem run_iff {r} : p.run = some r ↔ Successful p r := by
  rw [Program.run]
  constructor
  · intro ok
    obtain ⟨h,made,ok⟩ := unpack ok
    obtain ⟨c,ready,ok⟩ := unpack ok
    obtain ⟨trace,ran,ok⟩ := unpack ok
    obtain ⟨t,done,ok⟩ := unpack ok
    cases ok
    exact ⟨h,Test262.Enumerate.execute_iff.mp made,prepare_iff.mp ready,
      Objects.Enumerate.run_iff.mp ran,done⟩
  · rintro ⟨h,made,ready,ran,done⟩
    exact repack (Test262.Enumerate.execute_iff.mpr made) <|
      repack (prepare_iff.mpr ready) <| repack (Objects.Enumerate.run_iff.mpr ran) <|
      repack done rfl

theorem Successful.unique {a b : Report} (x : Successful p a) (y : Successful p b) :
    a = b := Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr y))

def Program.Success (p : Program) : Prop := ∃ r, Successful p r

theorem check_iff : p.check = true ↔ p.Success := by
  rw [Program.check]
  constructor
  · intro ok
    cases found : p.run with
    | none => rw [found] at ok; cases ok
    | some r => exact ⟨r,run_iff.mp found⟩
  · rintro ⟨r,hit⟩
    rw [run_iff.mpr hit]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,check_iff.mp checked⟩
end JsProof.Test262.EnumerateProxy
