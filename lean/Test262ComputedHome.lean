import Test262ComputedHomeCall

/-!
A changed prototype precedes the actual operation sequence. The resulting history witnesses one parent call per original SameValue observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedHome
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open ComputedAccess (fold Steps fold_iff)

def check (p : Program) : Bool :=
  match objects p with
  | none => false
  | some (home,proto,initialHeap) =>
    match bindPrototype initialHeap home proto with
    | none => false
    | some ready => (fold (perform home) ready p.probes).isSome

def Effects (p : Program) :=
  ∃ home proto created ready last, objects p = some (home,proto,created) ∧
    bindPrototype created home proto = some ready ∧ Steps (Observed home) ready p.probes last

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases init : objects p with
    | none => rw [check,init] at ok; cases ok
    | some objects =>
      obtain ⟨home,proto,start⟩ := objects
      rw [check,init] at ok
      cases changed : bindPrototype start home proto with
      | none => simp only [changed] at ok; cases ok
      | some h =>
        simp only [changed] at ok
        cases verified : fold (perform home) h p.probes with
        | none => rw [verified] at ok; cases ok
        | some final => exact ⟨home,proto,start,h,final,init,changed,(fold_iff perform_iff).mp verified⟩
  · rintro ⟨home,proto,start,h,final,init,changed,ran⟩
    have ok : fold (perform home) h p.probes = some final := (fold_iff perform_iff).mpr ran
    simp only [check,init,changed,ok,Option.isSome_some]

theorem Effects.every {p : Program} (run : Effects p) {a} (member : a ∈ p.probes) :
    ∃ (home proto : ObjectId) (created ready before after : Store),
      Objects.Prototypes.Modified created home (some proto) (.normal true,ready) ∧
      Observed home before a after := by
  obtain ⟨home,proto,start,h,_,_,edge,history⟩ := run
  obtain ⟨before,after,observation⟩ := history.each member
  exact ⟨home,proto,start,h,before,after,modified edge,observation⟩

theorem call_count {home h xs t} (ran : Steps (Observed home) h xs t) :
    t.extra.trace.length = h.extra.trace.length + xs.length := by
  induction ran with
  | done => rfl
  | next event _ ih =>
    obtain ⟨_,_,_,trace,_,_⟩ := event
    rw [ih,trace,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

end JsProof.Test262.ComputedHome
