import Test262RegExpArrowStep

/-! Recover the sequence of callbacks from a successful @@replace.
The existing algorithm collects result objects before conversion of
any replacement. Each call gets exactly the parameters computed from
that result, and its return value is converted on its outgoing heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (Frame library text)
open RegExpReplace (Current Material Extracted parameters)
open RegExpSubstitution (budget)

structure Site where
  frame : Frame
  fn : ObjectId
  count : String
  arrow : Arrow

def Site.ops (c : Site) :=
  RegExpCallback.install (library c.frame) c.fn (action c.count c.arrow)

theorem mode (c : Site) (h : World) :
    RegExpReplace.prepare c.ops h (.object c.fn) = some (.normal (.function (.object c.fn)),h) := by
  have yes : RegExpReplace.callable c.ops h (.object c.fn) = true :=
    (RegExpCallback.dispatch (library c.frame) c.fn (action c.count c.arrow) h .undef []).1
  rw [RegExpReplace.prepare,ite_eq_left yes]

inductive Trace (c : Site) (s : Text) :
    List ObjectId → Current → World → Text → World → Prop where
  | done : Trace c s [] a h (a.result s) h
  | next : Extracted c.ops.exec budget s.length i h (.normal m,u) →
      Applied c.count c.arrow u (parameters s m) value w →
      Strings.Coerced c.ops.exec.strings w value .string c.ops.exec.strings.codec.asText
        (.normal replacement,t) →
      Trace c s rest (a.insert s m replacement) t result z →
      Trace c s (i :: rest) a h result z

theorem trace {c : Site}
    (ok : RegExpReplace.Rendered c.ops.exec RegExpReplace.unboxed budget
      (.function (.object c.fn)) s ids a h (.normal result,t)) :
    Trace c s ids a h result t := by
  induction ids generalizing a h with
  | nil =>
    rw [RegExpReplace.Rendered] at ok
    cases ok
    exact .done
  | cons i is ih =>
    rw [RegExpReplace.Rendered] at ok
    cases ok with
    | normal painted more =>
      cases painted with
      | normal read appliedStep =>
        cases appliedStep with
        | normal repl eq =>
          cases eq
          have run := RegExpReplace.replacement_iff.mpr repl
          have body := (RegExpCallback.applies (library c.frame) c.fn (action c.count c.arrow)).mp run
          cases body with
          | normal performed coerced =>
            obtain ⟨_,_,same,act⟩ := applied performed
            cases same
            exact .next read act coerced (ih more)

def Observed (c : Site) (s : Text) (h : World) (result : Text) (t : World) :=
  ∃ v x flags w ids z,
    RegExpFlags.Accessed c.ops.exec.getter c.ops.flagsGetter c.ops.exec.fuel h c.frame.id
      Strings.Protocol.flags (.normal v,x) ∧
    Strings.Coerced c.ops.exec.strings x v .string c.ops.exec.strings.codec.asText
      (.normal flags,w) ∧
    RegExpReplace.Scanned c.ops.exec (Objects.RegExpMatches.request c.frame.id s flags)
      (c.ops.budget s) w (.normal ids,z) ∧ Trace c s ids {} z result t

theorem observed {c : Site} (valid : Strings.allowed s = true)
    (ok : RegExpSubstitution.Applied c.ops h (.object c.frame.id) (text s)
      (.object c.fn) (.normal (text result),t)) :
    Observed c s h result t := by
  obtain ⟨i,r,u,m,w,v,x,fl,y,ids,z,fin,rx,input,selected,first,second,gather,rendered,returned⟩ :=
    RegExpReplace.success ok
  cases rx
  cases returned
  have subject := Strings.coerce_iff.mpr input
  change Strings.toText c.ops.exec.strings h (.primitive (.text s)) = _ at subject
  rw [Strings.MatchCreation.primitive valid] at subject
  cases subject
  have prepared := RegExpReplace.prepare_iff.mpr selected
  rw [mode] at prepared
  cases prepared
  exact ⟨v,x,fl,y,ids,z,first,second,gather,trace rendered⟩

end JsProof.Test262.RegExpArrow
