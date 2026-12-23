import Standards.Sp80090a

/-! A vector that the kernel evaluates: the shortest for SHA-1 in ACVP's file on `Hash_df`. -/
namespace Standards.Sp80090a.Kernel

theorem Hash_df_SHA1 : int (Hash_df SHA1 [0] 160 (by decide)) = 0xfb9463a2db16415ebd14c615d6dcaf6494eb9bc3 := by
  decide +kernel

end Standards.Sp80090a.Kernel
