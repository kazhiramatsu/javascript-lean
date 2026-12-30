import ObjectIntlLocaleTrapsRow

/-!
A successful normal-completion projection of the sparse list scan.
The optional result refuses unsupported or abrupt cases. Both traps run
through the actual dispatchers, updating the heap at each call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleTraps
open Values (Text)
open Canonical (Tags add)
open Canonical.Effect (Memory Log)
open Assign (indexKey lengthKey)
open ArraySearch (toLength truncate)
open Locales (text)
set_option exponentiation.threshold 4096

def tags := [Tag.us,Tag.de,Tag.india,Tag.gb].map Tag.raw

def registerTag (names : Tags) : Outcome Log Text → Option (Tags × Memory)
  | (.normal tag,v) =>
    if Canonical.admitted tag tags then some (add names (Canonical.normalized tag),v) else none
  | _ => none

def consume (names : Tags) : Outcome Log Value → Option (Tags × Memory)
  | (.normal x,u) => (Canonical.render api u x).bind (registerTag names)
  | _ => none

def checkIndex (k : Nat) (names : Tags) : Outcome Log Bool → Option (Tags × Memory)
  | (.normal true,t) => (get t (indexKey k)).bind (consume names)
  | (.normal false,t) => some (names,t)
  | _ => none

def item (k : Nat) (names : Tags) (h : Memory) : Option (Tags × Memory) :=
  (has h (indexKey k)).bind (checkIndex k names)

def visit : Nat → Nat → Tags → Memory → Option (Tags × Memory)
  | 0,_,acc,h => some (acc,h)
  | n+1,k,acc,h => do
    let (names,t) ← item k acc h
    visit n (k+1) names t

def run (h : Memory) : Option (Tags × Memory) := do
  let (.normal i,t) ← ArraySearch.toObject api.indexed h (.object 5) | none
  let (.normal x,u) ← api.indexed.get t i lengthKey | none
  let (.normal n,v) ← Strings.toNumber api.strings u x | none
  visit (toLength (truncate n)) 0 [] v

inductive Visited (m : Method) : Nat → Nat → Tags → Log → Tags → Log → Prop where
  | done : Visited m 0 k names xs names xs
  | skip : Entry m k xs none → Visited m n (k+1) names (hit m k xs) all final →
    Visited m (n+1) k names xs all final
  | next : Entry m k xs (some t) → Visited m n (k+1) (add names t.raw) (seen m k xs) all final →
    Visited m (n+1) k names xs all final

theorem Visited.runs {m n k names xs all final} (steps : Visited m n k names xs all final) :
    visit n k names (memory m xs) = some (all,memory m final) := by
  induction steps with
  | done => rfl
  | skip absent _ ih =>
    cases absent with
    | absent yes =>
      rw [visit,item,has,Proxies.Presence.run_iff.mpr yes]
      exact ih
  | @next k xs t _ names _ _ present _ ih =>
    cases present with
    | present _ yes read cast tag =>
      have ok : Canonical.admitted t.raw tags = true := by cases t <;> rfl
      rw [visit,item,has,Proxies.Presence.run_iff.mpr yes,Option.bind_some,checkIndex,
        read,Option.bind_some,consume,cast,Option.bind_some,registerTag,ite_eq_left ok,tag.unchanged]
      exact ih

def path (m : Method) :=
  let a := seen m 1 (hit m 0 (length m))
  let b := seen m 3 (hit m 2 a)
  let c := seen m 5 (hit m 4 b)
  seen m 7 (hit m 6 c)

theorem walked (m : Method) : Visited m 8 0 [] (length m) tags (path m) := by
  refine .skip (skipped m _ _ (.inl rfl)) (.next (present m .us _) ?_)
  refine .skip (skipped m _ _ (.inr (.inl rfl))) (.next (present m .de _) ?_)
  refine .skip (skipped m _ _ (.inr (.inr (.inl rfl)))) (.next (present m .india _) ?_)
  exact .skip (skipped m _ _ (.inr (.inr (.inr rfl)))) (.next (present m .gb _) .done)

theorem executes (m : Method) : run (initial m) = some (tags,memory m (path m)) := by
  have len : api.indexed.get (initial m) 5 lengthKey =
      some (.normal (ArrayCallback.indexValue 8),memory m (length m)) := measured m
  have boxed : ArraySearch.toObject api.indexed (initial m) (.object 5) =
      some (.normal 5,initial m) := rfl
  have number : Strings.toNumber api.strings (memory m (length m)) (ArrayCallback.indexValue 8) =
      some (.normal (.ofNat 8),memory m (length m)) := rfl
  rw [run,boxed]
  simp only [Option.bind_eq_bind,Option.bind_some,len,number,ArraySearch.length_nat (n:=8) (by decide)]
  exact (walked m).runs

end JsProof.Objects.Intl.LocaleTraps
