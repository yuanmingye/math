import Inaba13.Schedule

/-! Assembly of the 48 certified portions into one real inequality.
This module can be checked independently of all numerical certificates. -/
namespace Inaba13.Fast

def Done (a : Schedule) : Prop := a.Valid → a.v.Sums

theorem close
    (h0 : Done job0)
    (h1 : Done job1)
    (h2 : Done job2)
    (h3 : Done job3)
    (h4 : Done job4)
    (h5 : Done job5)
    (h6 : Done job6)
    (h7 : Done job7)
    (h8 : Done job8)
    (h9 : Done job9)
    (h16 : Done job16)
    (h18 : Done job18)
    (h20 : Done job20)
    (h19 : Done job19)
    (h17 : Done job17)
    (h10 : Done job10)
    (h11 : Done job11)
    (h12 : Done job12)
    (h13 : Done job13)
    (h14 : Done job14)
    (h15 : Done job15)
    (h21 : Done job21)
    (h22 : Done job22)
    (h23 : Done job23)
    (h24 : Done job24)
    (h25 : Done job25)
    (h26 : Done job26)
    (h27 : Done job27)
    (h28 : Done job28)
    (h29 : Done job29)
    (h30 : Done job30)
    (h31 : Done job31)
    (h32 : Done job32)
    (h33 : Done job33)
    (h34 : Done job34)
    (h35 : Done job35)
    (h36 : Done job36)
    (h37 : Done job37)
    (h38 : Done job38)
    (h39 : Done job39)
    (h40 : Done job40)
    (h41 : Done job41)
    (h42 : Done job42)
    (h43 : Done job43)
    (h44 : Done job44)
    (h45 : Done job45)
    (h46 : Done job46)
    (h47 : Done job47) :
    Wide.Estimate := by
  apply estimate_of_jobs
  change ∀ a ∈ jobs, Done a
  simp only [jobs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h16, h18, h20, h19, h17, h10, h11, h12, h13, h14,
    h15, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, fun _ => True.intro⟩

end Inaba13.Fast
