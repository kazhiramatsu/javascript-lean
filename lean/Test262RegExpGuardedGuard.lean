import Test262RegExpGuardedCreate

/-! The method reference precedes argument evaluation. For the string
addition branch the first literal and the fresh matcher are distinct.
No upper bound on the engine's rendering algorithm is implicit here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpExec (execKey lastKey)
open RegExpDisplay (Original Render)
open Objects.RegExpContext.Entry (dispatch)
open StringMatchIterator (builtinExec)
open RegExpRecompile (scope ports readsFlags)
open PrimitiveHome (key)

def Conditions (render : Render) (p : Probe) : Prop :=
  match p.mode with
  | .print _ => spelling render p
  | _ => True

def reference (p : Probe) (h : World) : Option World :=
  match p.mode with
  | .testing _ => some h
  | _ => StringTrim.locate site h (text p.subject)

def Located (p : Probe) (h u : World) :=
  match p.mode with
  | .testing _ => h = u
  | _ => StringMethodLoan.Resolved site h (text p.subject) u

theorem located (ok : reference p h = some u) : Located p h u := by
  unfold Located
  unfold reference at ok
  cases branch : p.mode <;> rw [branch] at ok
  · exact Option.some.inj ok
  · exact StringTrim.located ok
  · exact StringTrim.located ok

def recompile (h : World) (i : ObjectId) (p : Probe) :=
  conversionCheck h i p && decide (search h 13 StringScripts.matchKey 3 = some none)

def prepare (p : Probe) (u : World) : Option (ObjectId × World) :=
  let (i,v) := u.allocate StringFlags.literal
  match p.mode with
  | .print _ =>
    if recompile v i p then some (v.allocate StringFlags.literal) else none
  | _ => some (i,v)

structure Rebuilt (r : Render) (p : Probe) (v : World)
    (i j : ObjectId) (t : World) : Prop where
  getText : RegExpToString.Executed (displayOps r i p) v (.object i) (.normal (displayed p),v)
  value : Conversion.Exotic.FromObject (conversions r i p) exoticKey v i none
    (.normal (text (displayed p)),v)
  concat : displayed p ++ ([] : Text) = displayed p ∧ Strings.allowed (displayed p) = true
  missing : Get StringScripts.getter v 13 StringScripts.matchKey (text (displayed p)) 3
    (.normal (.primitive .undef),v)
  allocated : v.allocate StringFlags.literal = (j,t)
  unseen : v.node j = none
  separate : j ≠ i
  initialized : Born p v j t

def Prepared (r : Render) (p : Probe) (u : World) (j : ObjectId) (t : World) :=
  ∃ i v, u.allocate StringFlags.literal = (i,v) ∧ u.node i = none ∧
    match p.mode with
    | .print _ => Rebuilt r p v i j t
    | _ => j = i ∧ t = v

theorem prepared (ok : prepare p u = some (j,t)) (valid : p.valid = true)
    (assumeSpelling : Conditions r p) : Prepared r p u j t := by
  let v := (u.allocate StringFlags.literal).2
  refine ⟨u.nodes.length,v,rfl,u.allocate_fresh StringFlags.literal,?_⟩
  unfold prepare at ok
  unfold Conditions at assumeSpelling
  cases branch : p.mode <;> rw [branch] at ok assumeSpelling
  · cases ok; exact ⟨rfl,rfl⟩
  · cases ok; exact ⟨rfl,rfl⟩
  · change (if recompile v u.nodes.length p then some (v.allocate StringFlags.literal) else none)
      = some (j,t) at ok
    split at ok
    next condition =>
      cases ok
      obtain ⟨check,missing⟩ := Bool.and_eq_true_iff.mp condition
      have bound := (ready valid).source
      have display := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).2).2
      have allowed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp display).2).2
      refine ⟨rendered display bound assumeSpelling,converted check bound assumeSpelling,
        ⟨List.append_nil _,allowed⟩,
        ⟨_,search_iff.mpr (of_decide_eq_true missing),read_iff.mpr rfl⟩,
        rfl,v.allocate_fresh StringFlags.literal,?_,born valid allowed _⟩
      change (u.nodes ++ [StringFlags.literal]).length ≠ u.nodes.length
      rw [List.length_append]
      exact Nat.succ_ne_self _
    next => cases ok

def guarded (p : Probe) (h : World) : Option World := do
  let u ← reference p h
  let (i,t) ← prepare p u
  if enabled t i p then some t else none

def Guarded (r : Render) (p : Probe) (h t : World) :=
  ∃ u i, Located p h u ∧ Prepared r p u i t ∧ Local t i p ∧ Result t i p ∧
    outcome (assertion p.mode) (assertion p.mode) = .success ∧ Continues h t .success

theorem succeeded (ok : guarded p h = some t) (condition : Conditions r p) :
    Guarded r p h t := by
  obtain ⟨u,ref,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,v⟩,built,done⟩ := Assign.bind_some_iff.mp more
  dsimp only at done
  split at done
  next active =>
    cases done
    have valid := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp active).1).1).1
    obtain ⟨loc,res⟩ := invoked active
    exact ⟨u,i,located ref,prepared built valid condition,loc,res,ordinary p.mode h t⟩
  next => cases done

end JsProof.Test262.RegExpGuarded
