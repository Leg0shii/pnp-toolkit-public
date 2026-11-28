# Data and endpoints
- Posted steps with statements: https://data.pequalnp.com/data/desk/gaps.json (what CI uses).
  Value steps: kind "value", lane "atlas", template with @@VALUE@@, value_max, pr_open and pr_numbers as strings.
- Desk: https://pequalnp.com/desk/status (held counts; value steps are not listed), /desk/step?gap=ID,
  /desk/next?handle=Leg0shii, /desk/beat?lease=, /desk/release?lease=&reason=.
- Leaderboard: https://data.pequalnp.com/head.json -> files.contributors -> data/contributors.<hash>.json.
- Team state: /mnt/project-files/team/ (README, ASSIGN, TARGETS, STATUS-<role>.md, each <= 15 lines).
