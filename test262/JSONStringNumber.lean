namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONStringNumber.Program := jsonStringNumberSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONStringNumber.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONStringNumber.parse proposal.1 = some proposal.2 := by kernel_rfl
def rows0 := proposal.2.rows
theorem group0 : JSONStringNumber.checkRows proposal.2.loop (rows0.take 1) = true := by kernel_rfl
def rows1 := rows0.drop 1
theorem group1 : JSONStringNumber.checkRows proposal.2.loop (rows1.take 1) = true := by kernel_rfl
def rows2 := rows1.drop 1
theorem group2 : JSONStringNumber.checkRows proposal.2.loop (rows2.take 1) = true := by kernel_rfl
def rows3 := rows2.drop 1
theorem group3 : JSONStringNumber.checkRows proposal.2.loop (rows3.take 1) = true := by kernel_rfl
def rows4 := rows3.drop 1
theorem group4 : JSONStringNumber.checkRows proposal.2.loop (rows4.take 1) = true := by kernel_rfl
def rows5 := rows4.drop 1
theorem group5 : JSONStringNumber.checkRows proposal.2.loop (rows5.take 1) = true := by kernel_rfl
def rows6 := rows5.drop 1
theorem group6 : JSONStringNumber.checkRows proposal.2.loop (rows6.take 1) = true := by kernel_rfl
def rows7 := rows6.drop 1
theorem group7 : JSONStringNumber.checkRows proposal.2.loop (rows7.take 1) = true := by kernel_rfl
def rows8 := rows7.drop 1
theorem group8 : JSONStringNumber.checkRows proposal.2.loop (rows8.take 1) = true := by kernel_rfl
def rows9 := rows8.drop 1
theorem group9 : JSONStringNumber.checkRows proposal.2.loop (rows9.take 1) = true := by kernel_rfl
def rows10 := rows9.drop 1
theorem group10 : JSONStringNumber.checkRows proposal.2.loop (rows10.take 1) = true := by kernel_rfl
def rows11 := rows10.drop 1
theorem group11 : JSONStringNumber.checkRows proposal.2.loop (rows11.take 1) = true := by kernel_rfl
def rows12 := rows11.drop 1
theorem group12 : JSONStringNumber.checkRows proposal.2.loop (rows12.take 1) = true := by kernel_rfl
def rows13 := rows12.drop 1
theorem group13 : JSONStringNumber.checkRows proposal.2.loop (rows13.take 1) = true := by kernel_rfl
def rows14 := rows13.drop 1
theorem group14 : JSONStringNumber.checkRows proposal.2.loop (rows14.take 1) = true := by kernel_rfl
def rows15 := rows14.drop 1
theorem group15 : JSONStringNumber.checkRows proposal.2.loop (rows15.take 1) = true := by kernel_rfl
def rows16 := rows15.drop 1
theorem group16 : JSONStringNumber.checkRows proposal.2.loop (rows16.take 1) = true := by kernel_rfl
def rows17 := rows16.drop 1
theorem group17 : JSONStringNumber.checkRows proposal.2.loop (rows17.take 1) = true := by kernel_rfl
def rows18 := rows17.drop 1
theorem group18 : JSONStringNumber.checkRows proposal.2.loop (rows18.take 1) = true := by kernel_rfl
def rows19 := rows18.drop 1
theorem group19 : JSONStringNumber.checkRows proposal.2.loop (rows19.take 1) = true := by kernel_rfl
def rows20 := rows19.drop 1
theorem group20 : JSONStringNumber.checkRows proposal.2.loop (rows20.take 1) = true := by kernel_rfl
def rows21 := rows20.drop 1
theorem group21 : JSONStringNumber.checkRows proposal.2.loop (rows21.take 1) = true := by kernel_rfl
def rows22 := rows21.drop 1
theorem group22 : JSONStringNumber.checkRows proposal.2.loop (rows22.take 1) = true := by kernel_rfl
def rows23 := rows22.drop 1
theorem group23 : JSONStringNumber.checkRows proposal.2.loop (rows23.take 1) = true := by kernel_rfl
def rows24 := rows23.drop 1
theorem group24 : JSONStringNumber.checkRows proposal.2.loop (rows24.take 1) = true := by kernel_rfl
def rows25 := rows24.drop 1
theorem group25 : JSONStringNumber.checkRows proposal.2.loop (rows25.take 1) = true := by kernel_rfl
def rows26 := rows25.drop 1
theorem group26 : JSONStringNumber.checkRows proposal.2.loop (rows26.take 1) = true := by kernel_rfl
def rows27 := rows26.drop 1
theorem group27 : JSONStringNumber.checkRows proposal.2.loop (rows27.take 1) = true := by kernel_rfl
def rows28 := rows27.drop 1
theorem group28 : JSONStringNumber.checkRows proposal.2.loop (rows28.take 1) = true := by kernel_rfl
def rows29 := rows28.drop 1
theorem group29 : JSONStringNumber.checkRows proposal.2.loop (rows29.take 1) = true := by kernel_rfl
def rows30 := rows29.drop 1
theorem group30 : JSONStringNumber.checkRows proposal.2.loop (rows30.take 1) = true := by kernel_rfl
def rows31 := rows30.drop 1
theorem group31 : JSONStringNumber.checkRows proposal.2.loop (rows31.take 1) = true := by kernel_rfl
def rows32 := rows31.drop 1
theorem group32 : JSONStringNumber.checkRows proposal.2.loop (rows32.take 1) = true := by kernel_rfl
def rows33 := rows32.drop 1
theorem group33 : JSONStringNumber.checkRows proposal.2.loop (rows33.take 1) = true := by kernel_rfl
def rows34 := rows33.drop 1
theorem group34 : JSONStringNumber.checkRows proposal.2.loop (rows34.take 1) = true := by kernel_rfl
def rows35 := rows34.drop 1
theorem group35 : JSONStringNumber.checkRows proposal.2.loop (rows35.take 1) = true := by kernel_rfl
def rows36 := rows35.drop 1
theorem group36 : JSONStringNumber.checkRows proposal.2.loop (rows36.take 1) = true := by kernel_rfl
def rows37 := rows36.drop 1
theorem group37 : JSONStringNumber.checkRows proposal.2.loop (rows37.take 1) = true := by kernel_rfl
def rows38 := rows37.drop 1
theorem group38 : JSONStringNumber.checkRows proposal.2.loop (rows38.take 1) = true := by kernel_rfl
def rows39 := rows38.drop 1
theorem group39 : JSONStringNumber.checkRows proposal.2.loop (rows39.take 1) = true := by kernel_rfl
def rows40 := rows39.drop 1
theorem group40 : JSONStringNumber.checkRows proposal.2.loop (rows40.take 1) = true := by kernel_rfl
def rows41 := rows40.drop 1
theorem group41 : JSONStringNumber.checkRows proposal.2.loop (rows41.take 1) = true := by kernel_rfl
def rows42 := rows41.drop 1
theorem group42 : JSONStringNumber.checkRows proposal.2.loop (rows42.take 1) = true := by kernel_rfl
def rows43 := rows42.drop 1
theorem group43 : JSONStringNumber.checkRows proposal.2.loop (rows43.take 1) = true := by kernel_rfl
def rows44 := rows43.drop 1
theorem group44 : JSONStringNumber.checkRows proposal.2.loop (rows44.take 1) = true := by kernel_rfl
def rows45 := rows44.drop 1
theorem group45 : JSONStringNumber.checkRows proposal.2.loop (rows45.take 1) = true := by kernel_rfl
def rows46 := rows45.drop 1
theorem group46 : JSONStringNumber.checkRows proposal.2.loop (rows46.take 1) = true := by kernel_rfl
def rows47 := rows46.drop 1
theorem group47 : JSONStringNumber.checkRows proposal.2.loop (rows47.take 1) = true := by kernel_rfl
def rows48 := rows47.drop 1
theorem group48 : JSONStringNumber.checkRows proposal.2.loop (rows48.take 1) = true := by kernel_rfl
def rows49 := rows48.drop 1
theorem group49 : JSONStringNumber.checkRows proposal.2.loop (rows49.take 1) = true := by kernel_rfl
def rows50 := rows49.drop 1
theorem group50 : JSONStringNumber.checkRows proposal.2.loop (rows50.take 1) = true := by kernel_rfl
def rows51 := rows50.drop 1
theorem group51 : JSONStringNumber.checkRows proposal.2.loop (rows51.take 1) = true := by kernel_rfl
def rows52 := rows51.drop 1
theorem group52 : JSONStringNumber.checkRows proposal.2.loop (rows52.take 1) = true := by kernel_rfl
def rows53 := rows52.drop 1
theorem group53 : JSONStringNumber.checkRows proposal.2.loop (rows53.take 1) = true := by kernel_rfl
def rows54 := rows53.drop 1
theorem group54 : JSONStringNumber.checkRows proposal.2.loop (rows54.take 1) = true := by kernel_rfl
def rows55 := rows54.drop 1
theorem group55 : JSONStringNumber.checkRows proposal.2.loop (rows55.take 1) = true := by kernel_rfl
def rows56 := rows55.drop 1
theorem group56 : JSONStringNumber.checkRows proposal.2.loop (rows56.take 1) = true := by kernel_rfl
def rows57 := rows56.drop 1
theorem group57 : JSONStringNumber.checkRows proposal.2.loop (rows57.take 1) = true := by kernel_rfl
def rows58 := rows57.drop 1
theorem group58 : JSONStringNumber.checkRows proposal.2.loop (rows58.take 1) = true := by kernel_rfl
def rows59 := rows58.drop 1
theorem group59 : JSONStringNumber.checkRows proposal.2.loop (rows59.take 1) = true := by kernel_rfl
def rows60 := rows59.drop 1
theorem group60 : JSONStringNumber.checkRows proposal.2.loop (rows60.take 1) = true := by kernel_rfl
def rows61 := rows60.drop 1
theorem group61 : JSONStringNumber.checkRows proposal.2.loop (rows61.take 1) = true := by kernel_rfl
def rows62 := rows61.drop 1
theorem group62 : JSONStringNumber.checkRows proposal.2.loop (rows62.take 1) = true := by kernel_rfl
def rows63 := rows62.drop 1
theorem group63 : JSONStringNumber.checkRows proposal.2.loop (rows63.take 1) = true := by kernel_rfl
def rows64 := rows63.drop 1
theorem group64 : JSONStringNumber.checkRows proposal.2.loop (rows64.take 1) = true := by kernel_rfl
def rows65 := rows64.drop 1
theorem group65 : JSONStringNumber.checkRows proposal.2.loop (rows65.take 1) = true := by kernel_rfl
def rows66 := rows65.drop 1
theorem group66 : JSONStringNumber.checkRows proposal.2.loop (rows66.take 1) = true := by kernel_rfl
def rows67 := rows66.drop 1
theorem group67 : JSONStringNumber.checkRows proposal.2.loop (rows67.take 1) = true := by kernel_rfl
def rows68 := rows67.drop 1
theorem lastGroup : JSONStringNumber.checkRows proposal.2.loop rows68 = true := by kernel_rfl
theorem accepted : JSONStringNumber.check proposal.2 = true := by
  apply JSONStringNumber.splitRows 1 rows0 group0
  apply JSONStringNumber.splitRows 1 rows1 group1
  apply JSONStringNumber.splitRows 1 rows2 group2
  apply JSONStringNumber.splitRows 1 rows3 group3
  apply JSONStringNumber.splitRows 1 rows4 group4
  apply JSONStringNumber.splitRows 1 rows5 group5
  apply JSONStringNumber.splitRows 1 rows6 group6
  apply JSONStringNumber.splitRows 1 rows7 group7
  apply JSONStringNumber.splitRows 1 rows8 group8
  apply JSONStringNumber.splitRows 1 rows9 group9
  apply JSONStringNumber.splitRows 1 rows10 group10
  apply JSONStringNumber.splitRows 1 rows11 group11
  apply JSONStringNumber.splitRows 1 rows12 group12
  apply JSONStringNumber.splitRows 1 rows13 group13
  apply JSONStringNumber.splitRows 1 rows14 group14
  apply JSONStringNumber.splitRows 1 rows15 group15
  apply JSONStringNumber.splitRows 1 rows16 group16
  apply JSONStringNumber.splitRows 1 rows17 group17
  apply JSONStringNumber.splitRows 1 rows18 group18
  apply JSONStringNumber.splitRows 1 rows19 group19
  apply JSONStringNumber.splitRows 1 rows20 group20
  apply JSONStringNumber.splitRows 1 rows21 group21
  apply JSONStringNumber.splitRows 1 rows22 group22
  apply JSONStringNumber.splitRows 1 rows23 group23
  apply JSONStringNumber.splitRows 1 rows24 group24
  apply JSONStringNumber.splitRows 1 rows25 group25
  apply JSONStringNumber.splitRows 1 rows26 group26
  apply JSONStringNumber.splitRows 1 rows27 group27
  apply JSONStringNumber.splitRows 1 rows28 group28
  apply JSONStringNumber.splitRows 1 rows29 group29
  apply JSONStringNumber.splitRows 1 rows30 group30
  apply JSONStringNumber.splitRows 1 rows31 group31
  apply JSONStringNumber.splitRows 1 rows32 group32
  apply JSONStringNumber.splitRows 1 rows33 group33
  apply JSONStringNumber.splitRows 1 rows34 group34
  apply JSONStringNumber.splitRows 1 rows35 group35
  apply JSONStringNumber.splitRows 1 rows36 group36
  apply JSONStringNumber.splitRows 1 rows37 group37
  apply JSONStringNumber.splitRows 1 rows38 group38
  apply JSONStringNumber.splitRows 1 rows39 group39
  apply JSONStringNumber.splitRows 1 rows40 group40
  apply JSONStringNumber.splitRows 1 rows41 group41
  apply JSONStringNumber.splitRows 1 rows42 group42
  apply JSONStringNumber.splitRows 1 rows43 group43
  apply JSONStringNumber.splitRows 1 rows44 group44
  apply JSONStringNumber.splitRows 1 rows45 group45
  apply JSONStringNumber.splitRows 1 rows46 group46
  apply JSONStringNumber.splitRows 1 rows47 group47
  apply JSONStringNumber.splitRows 1 rows48 group48
  apply JSONStringNumber.splitRows 1 rows49 group49
  apply JSONStringNumber.splitRows 1 rows50 group50
  apply JSONStringNumber.splitRows 1 rows51 group51
  apply JSONStringNumber.splitRows 1 rows52 group52
  apply JSONStringNumber.splitRows 1 rows53 group53
  apply JSONStringNumber.splitRows 1 rows54 group54
  apply JSONStringNumber.splitRows 1 rows55 group55
  apply JSONStringNumber.splitRows 1 rows56 group56
  apply JSONStringNumber.splitRows 1 rows57 group57
  apply JSONStringNumber.splitRows 1 rows58 group58
  apply JSONStringNumber.splitRows 1 rows59 group59
  apply JSONStringNumber.splitRows 1 rows60 group60
  apply JSONStringNumber.splitRows 1 rows61 group61
  apply JSONStringNumber.splitRows 1 rows62 group62
  apply JSONStringNumber.splitRows 1 rows63 group63
  apply JSONStringNumber.splitRows 1 rows64 group64
  apply JSONStringNumber.splitRows 1 rows65 group65
  apply JSONStringNumber.splitRows 1 rows66 group66
  apply JSONStringNumber.splitRows 1 rows67 group67
  exact lastGroup
theorem proved : ∀ strict, JSONStringNumber.Pass strict (script strict raw) :=
  JSONStringNumber.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONStringNumber.lexAll JSONStringNumber.parse strict (script strict raw)
      JSONNumberFile.Evidence :=
  fun strict _ w => (JSONNumberFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
