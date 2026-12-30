import Test262RegExpReplaceTraceCallback

/-! The user flags getter reads two lexical bindings. The independent
global and unicode getters log if touched. All of the match objects are
collected before the second, possibly observably different, indexed
reads during substitution. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpReplaceTrace
open Objects
open Values (Text Number)
open Assign (indexKey lengthKey)
open PrimitiveHome (key)
open RegExpTrace

def flags (g u : Bool) : Text := (if g then [103] else []) ++ if u then [117] else []

def receiver : Object :=
  {prototype := some 0
   properties := [(key "global",via 15),(key "unicode",via 16)] ++ cursorFields}

def ops (r : Replacer) : RegExpMatches.Ops State :=
  ⟨matcher r,17,arrayProto,fun _ => 32⟩

def box : RegExpReplace.Boxer State := fun _ _ => none

def render (r : Replacer) := RegExpReplace.render (ops r).exec box 32

def apply (d : Input) (r : Replacer) (h : World) :=
  RegExpReplace.run (ops r) (render r) h (.object original) (str d.target) r.value

def Replaced (d : Input) (r : Replacer) (h : World) (value : Text) (t : World) :=
  RegExpReplace.Executed (ops r) (render r) h (.object original) (str d.target)
    r.value (.normal (str value),t)

theorem replace_iff {d : Input} {r : Replacer} {h t : World} {v : Text} :
    apply d r h = some (.normal (str v),t) ↔ Replaced d r h v t :=
  RegExpReplace.run_iff

theorem primitive_target {api : Strings.Ops State} {h t : World}
    {x y : Text} (ok : Strings.Coerced api h (str x) .string api.codec.asText (.normal y,t)) :
    y = x ∧ t = h ∧ Strings.allowed x = true := by
  have hit := Strings.coerce_iff.mpr ok
  change ((if Strings.allowed x then some (Completion.normal x) else none).map
    fun v => (v,h)) = some (.normal y,t) at hit
  split at hit
  next valid => cases hit; exact ⟨rfl,rfl,valid⟩
  · cases hit

theorem two_phases {d : Input} {r : Replacer} {h t : World} {v : Text}
    (done : Replaced d r h v t) :
    ∃ mode f ids y z,
      RegExpReplace.Scanned (matcher r) (RegExpMatches.request original d.target f)
        32 y (.normal ids,z) ∧
      RegExpReplace.Rendered (matcher r) box 32 mode d.target ids {} z (.normal v,t) := by
  obtain ⟨id,s,_,mode,_,_,_,f,y,ids,z,text,base,coerced,_,_,_,scan,paint,result⟩ :=
    RegExpReplace.success done
  cases base
  cases result
  obtain ⟨rfl,_,_⟩ := primitive_target coerced
  exact ⟨mode,f,ids,y,z,scan,paint⟩

theorem first_read {h : World} {i : ObjectId} {s : Text} {m : Match}
    (live : h.extra.proxies.lookup i = some m) (other : m.second = some s)
    (seen : prior h.extra.history i = false) :
    trap h (i+3) (i+2) (i+1) (indexKey 0) (.object i) =
      readPlain (note (.result i (indexKey 0)) h) (i+1) (indexKey 0) := by
  unfold trap
  dsimp only
  rw [live]
  dsimp only
  have ids : (i+1 == i+1 && i+2 == i+2 && i+3 == i+3) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Nat.beq_refl (i+1), Nat.beq_refl (i+2)⟩,Nat.beq_refl (i+3)⟩
  rw [ite_eq_left ids,other]
  dsimp only
  apply ite_eq_right
  intro yes
  have c := seen.symm.trans yes.2
  cases c

theorem second_read {h : World} {i : ObjectId} {s : Text} {m : Match}
    (live : h.extra.proxies.lookup i = some m) (other : m.second = some s)
    (seen : prior h.extra.history i = true) :
    trap h (i+3) (i+2) (i+1) (indexKey 0) (.object i) =
      (.normal (str s),note (.result i (indexKey 0)) h) := by
  unfold trap
  dsimp only
  rw [live]
  dsimp only
  have ids : (i+1 == i+1 && i+2 == i+2 && i+3 == i+3) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Nat.beq_refl (i+1), Nat.beq_refl (i+2)⟩,Nat.beq_refl (i+3)⟩
  rw [ite_eq_left ids,other]
  dsimp only
  rw [ite_eq_left ⟨rfl,seen⟩]

end JsProof.Test262.RegExpReplaceTrace
