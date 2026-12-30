import Test262RegExpReplaceCounterBody

/-! A successful replacement factors into one complete scan, then
one ordered pair of post-increments per extracted match. A matching
failure cannot silently drop a callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpReplaceCounter
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open RegExpTemplate (Frame text library)
open RegExpTemplate (Created create created)
open RegExpExecArguments (read Saw saw)
open RegExpGlobalUpdate (Site Prepared prepare prepared)
open RegExpClosures (localVar write)
open RegExpExec (lastKey)
open RegExpRecompile (number)
open RegExpReplace (Rendered Extracted Scanned Current unboxed)
open RegExpSubstitution (Applied budget)

inductive Visits (x : Frame) (c : Closure) (fn : ObjectId) (s : Text) :
    List ObjectId → World → World → Prop where
  | nil : Visits x c fn s [] h h
  | next :
      Extracted (installed x c fn).exec budget s.length i h (.normal m,u) →
      Compared x.id c u t →
      Strings.Coerced (installed x c fn).exec.strings t (text c.result) .string
        (installed x c fn).exec.strings.codec.asText (.normal value,v) →
      Visits x c fn s rest v w → Visits x c fn s (i :: rest) h w

theorem visits (done : Rendered (installed x c fn).exec unboxed budget (.function (.object fn))
    s hits a h (.normal output,t)) : Visits x c fn s hits h t := by
  induction hits generalizing a h with
  | nil =>
    rw [Rendered] at done
    cases done
    exact .nil
  | cons i rest ih =>
    rw [Rendered] at done
    cases done with
    | normal first tail =>
      cases first with
      | normal got rep =>
        cases rep with
        | normal made eq =>
          cases eq
          obtain ⟨u,cmp,cast⟩ := callback (x := x) (c := c) (fn := fn)
            (RegExpReplace.functional_iff.mpr made)
          exact .next got cmp cast (ih tail)

def Ordered (x : Frame) (c : Closure) (fn : ObjectId) (arg : Objects.Value) (h t : World) :=
  ∃ subject flags before hits after,
    Scanned (installed x c fn).exec (Objects.RegExpMatches.request x.id subject flags)
      ((installed x c fn).budget subject) before (.normal hits,after) ∧
    Visits x c fn subject hits after t ∧
    ∃ w value u, Strings.Coerced (installed x c fn).exec.strings h arg .string
      (installed x c fn).exec.strings.codec.asText (.normal subject,w) ∧
      RegExpFlags.Accessed (installed x c fn).exec.getter (installed x c fn).flagsGetter
        (installed x c fn).exec.fuel w x.id Strings.Protocol.flags (.normal value,u) ∧
      Strings.Coerced (installed x c fn).exec.strings u value .string
        (installed x c fn).exec.strings.codec.asText (.normal flags,before)

theorem ordered (done : Applied (installed x c fn) h (.object x.id) arg (.object fn)
    (.normal out,t)) : Ordered x c fn arg h t := by
  obtain ⟨i,s,w,mode,z,f,u,flags,before,hits,after,res,id,cast,prep,get,conv,scan,render,_⟩ :=
    RegExpReplace.success done
  cases id
  have yes : RegExpReplace.callable (installed x c fn) w (.object fn) = true :=
    (RegExpCallback.dispatch (library x) fn (body x.id c) w .undef []).1
  rw [RegExpReplace.Prepared,ite_eq_left yes] at prep
  cases prep
  exact ⟨s,flags,before,hits,after,scan,visits render,w,f,u,cast,get,conv⟩

end JsProof.Test262.RegExpReplaceCounter
