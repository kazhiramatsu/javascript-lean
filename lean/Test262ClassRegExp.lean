import Test262ClassRegExpConstruct

/-!
Dispatch first resolves the method on the constructed receiver. The
test path reads exec again as required by RegExpExec. The descriptor
probe operates on the same nodes left by every preceding command.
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

open RegExpCursor (invoke argument Invoked boolean)

def Call.check (x : Call) (v : V) : Bool :=
  match x.expected with
  | none => true
  | some expected => decide (v = boolean expected)

def runCall (c : Context) (h : World) (x : Call) : Option World := do
  let (.normal v,t) ← invoke c x.method h (argument x.text) | none
  guard (x.check v)
  return t

def Called (c : Context) (h : World) (x : Call) (t : World) :=
  ∃ v, Invoked c x.method h (argument x.text) (.normal v,t) ∧ x.check v = true

def graph (h : World) : GeneratorMeta.World := {helpers := .property,heap := ⟨h.nodes,()⟩}

def probe (c : Context) (h : World) : Option Probe → Option Unit
  | none => some ()
  | some q => do
    let (_,_) ← q.run (graph h) c.id RegExpExec.lastKey
    return ()

def Probed (c : Context) (h : World) : Option Probe → Prop
  | none => True
  | some q => ∃ d t, GeneratorMeta.Probed (graph h) c.id RegExpExec.lastKey q d t

def execute (c : Context) (q : Option Probe) (h : World) : List Call → Option Unit
  | [] => probe c h q
  | x::xs => do execute c q (← runCall c h x) xs

inductive Steps (c : Context) (q : Option Probe) : World → List Call → Prop
  | done {h} : Probed c h q → Steps c q h []
  | more {h x xs t} : Called c h x t → Steps c q t xs → Steps c q h (x::xs)

def run (p : Program) : Option Unit := do
  let (c,h) ← create p.pattern
  execute c p.probe h p.calls

def Satisfied (p : Program) :=
  ∃ c h, Created p.pattern c h ∧ Steps c p.probe h p.calls

variable {c : Context} {h t : World} {x : Call} {xs : List Call} {q : Option Probe}

theorem called (ok : runCall c h x = some t) : Called c h x t := by
  obtain ⟨⟨out,_⟩,ran,more⟩ := unpack ok
  cases out with
  | normal v =>
    obtain ⟨_,checked,done⟩ := unpack more
    cases done
    exact ⟨_,RegExpCursor.invoked ran,guarded checked⟩
  | _ => cases more

theorem probed (ok : probe c h q = some ()) : Probed c h q := by
  cases q with
  | none => exact True.intro
  | some =>
    obtain ⟨⟨_,_⟩,hit,_⟩ := unpack ok
    exact ⟨_,_,GeneratorMeta.probed hit⟩

theorem steps (ok : execute c q h xs = some ()) : Steps c q h xs := by
  induction xs generalizing h with
  | nil => exact .done (probed ok)
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := unpack ok
    exact .more (called one) (ih rest)

def Program.helper (p : Program) := p.probe.isSome

def Program.accept (helpers : Bool) (p : Program) := decide (p.helper = helpers) && (run p).isSome
def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) := p.helper = helpers ∧ Satisfied p

variable {p : Program} {helpers : Bool}


theorem satisfied (ok : run p = some ()) : Satisfied p := by
  obtain ⟨⟨_,_⟩,made,ran⟩ := unpack ok
  exact ⟨_,_,created made,steps ran⟩

theorem accept_sound (ok : p.accept helpers = true) : Passed helpers p := by
  obtain ⟨mode,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true mode,satisfied ?_⟩
  cases result : run p with
  | none => rw [result] at ran;cases ran
  | some u => cases u;exact rfl

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_sound checked⟩
end JsProof.Test262.ClassRegExp
